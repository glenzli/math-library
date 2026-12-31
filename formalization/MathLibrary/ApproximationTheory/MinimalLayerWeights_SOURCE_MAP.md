# Approximation theory — Ch.75 true minimal layer weights and formal generating series, complete Exercise1

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source7–24 and paired exercise1 108–112, solution4192–4200.

- 7–24 theorem h-75ca3f1fad4a88b9: 真实嵌套周期网格G_l、最小层H_j及零层1、正层2^(j−1)节点数；任意实际x∈H_j，其真实归一Q_l点权重为j≤l时2^(-l)否则0；真实差值点权重三分段0、2^(-j)、−2^(-l)，含零层Q_{−1}=0；真实归一gV的0阶1、正阶−2^(−u)，Mathlib真实形式幂级数V=(1−X)/(1−X/2)=1−(X/2)/(1−X/2)。 使用已验rH覆盖和互斥及实际bQWeight/bDWeight，从真实隶属推出最小层刻画，严格三种层级分情形及负权重幂因子；对PowerSeries.mk真实系数逐项验证乘可逆线性分母得1−X并求逆，非把解析求和假定为形式系列。仅计7–24。
- 108–112 exercise h-c66af868c7dc2fd5: 完整配答1：从真实一维嵌套最小层隶属、Q点权重和Δ逐层差推三分段，真实零层权重1及归一gV系数，实际形式幂级数V及其两个等价有理表示完全对应。 直接复用已验真实最小层、实际归一差权重、真实PowerSeries系数和线性分母可逆计算，完整原题108–112及配答4192–4200。
