//! Shared lowering context and construct/mutator helpers for AWS CDK v2 (TS & Python).

use std::collections::HashMap;

use super::PropVal;
use super::helpers::canon_key;

pub(super) struct CdkLowerCtx {
    pub(super) env: HashMap<String, PropVal>,
    pub(super) var_to_resource: HashMap<String, usize>,
    pub(super) alias_to_module: HashMap<String, String>,
}

impl CdkLowerCtx {
    pub(super) fn new() -> Self {
        Self {
            env: HashMap::new(),
            var_to_resource: HashMap::new(),
            alias_to_module: HashMap::new(),
        }
    }

    pub(super) fn normalize_construct_kind(&self, raw: &str) -> String {
        let trimmed = raw.trim();
        if let Some((prefix, rest)) = trimmed.split_once('.') {
            if let Some(module) = self.alias_to_module.get(prefix) {
                return format!("{module}.{rest}");
            }
            return format!("{prefix}.{rest}");
        }
        if let Some(module) = self.alias_to_module.get(trimmed) {
            return format!("{module}.{trimmed}");
        }
        trimmed.to_string()
    }
}
pub(super) fn split_method_call(callee: &str) -> Option<(&str, &str)> {
    // Find the last `.` that is outside parentheses/brackets.
    let mut depth = 0i32;
    let bytes = callee.as_bytes();
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b')' | b']' | b'}' => depth += 1,
            b'(' | b'[' | b'{' => depth -= 1,
            b'.' if depth == 0 => {
                let recv = &callee[..i];
                let method = callee[i + 1..].trim();
                if !recv.is_empty() && !method.is_empty() {
                    return Some((recv, method));
                }
            }
            _ => {}
        }
    }
    None
}
pub(super) fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_' || first == '$')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}
pub(super) fn is_tracked_cdk_construct(kind: &str) -> bool {
    let short = kind.rsplit('.').next().unwrap_or(kind);
    matches!(
        short,
        "Bucket"
            | "CfnBucket"
            | "SecurityGroup"
            | "CfnSecurityGroup"
            | "CfnSecurityGroupIngress"
            | "PolicyStatement"
            | "Policy"
            | "PolicyDocument"
            | "ManagedPolicy"
            | "Role"
            | "User"
            | "Group"
            | "DatabaseInstance"
            | "DatabaseCluster"
            | "DatabaseInstanceFromSnapshot"
            | "ServerlessCluster"
            | "CfnDBInstance"
            | "CfnDBCluster"
            | "Function"
            | "NodejsFunction"
            | "PythonFunction"
            | "DockerImageFunction"
            | "FunctionUrl"
            | "Volume"
            | "CfnVolume"
            | "FileSystem"
            | "Queue"
            | "Topic"
            | "Stream"
            | "Table"
            | "TableV2"
            | "Domain"
            | "Cluster"
            | "CfnCluster"
            | "FargateCluster"
            | "CfnReplicationGroup"
            | "CfnCacheCluster"
            | "LogGroup"
            | "CfnLogGroup"
            | "Key"
            | "CfnKey"
            | "RestApi"
            | "HttpApi"
            | "Method"
            | "Distribution"
            | "CloudFrontWebDistribution"
            | "ApplicationLoadBalancer"
            | "ApplicationListener"
            | "NetworkLoadBalancer"
            | "DomainName"
            | "ContainerDefinition"
            | "TaskDefinition"
            | "FargateTaskDefinition"
            | "Ec2TaskDefinition"
            | "Project"
            | "PipelineProject"
            | "Instance"
            | "LaunchTemplate"
            | "AutoScalingGroup"
            | "Repository"
            | "UserPool"
            | "Trail"
    )
}

pub(super) fn is_known_cdk_mutator(method: &str) -> bool {
    matches!(
        canon_key(method).as_str(),
        "addingressrule"
            | "grantpublicaccess"
            | "addfunctionurl"
            | "addmethod"
            | "addlistener"
            | "addcontainer"
            | "addtopolicy"
            | "addtorolepolicy"
            | "addtoresourcepolicy"
            | "addmanagedpolicy"
            | "addenvironment"
    )
}

pub(super) fn infer_kind_from_mutator(method: &str) -> &'static str {
    match canon_key(method).as_str() {
        "addingressrule" => "ec2.SecurityGroup",
        "grantpublicaccess" => "s3.Bucket",
        "addfunctionurl" | "addenvironment" => "lambda.Function",
        "addmethod" => "apigateway.Resource",
        "addlistener" => "elbv2.ApplicationLoadBalancer",
        "addcontainer" => "ecs.TaskDefinition",
        _ => "iam.Role",
    }
}

pub(super) fn extract_cdk_construct_name_and_props(
    kind: &str,
    args: &[PropVal],
    binding_var: Option<&str>,
) -> (String, Vec<(String, PropVal)>) {
    // 1-arg config constructs like `new iam.PolicyStatement({ ... })`
    if args.len() == 1
        && let Some(entries) = args[0].as_map()
    {
        return (binding_var.unwrap_or(kind).to_string(), entries.to_vec());
    }

    // Standard CDK Construct(scope, id, props)
    let name = args
        .get(1)
        .and_then(PropVal::as_str)
        .map(str::to_string)
        .or_else(|| binding_var.map(str::to_string))
        .unwrap_or_else(|| kind.to_string());

    let props = args
        .get(2)
        .and_then(PropVal::as_map)
        .map(|m| m.to_vec())
        .or_else(|| args.get(1).and_then(PropVal::as_map).map(|m| m.to_vec()))
        .unwrap_or_default();

    (name, props)
}
