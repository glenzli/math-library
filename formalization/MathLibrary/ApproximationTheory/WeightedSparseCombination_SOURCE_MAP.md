# Approximation theory — Ch.74 general positive weighted combination and boundary; full Exercise1

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete sources7–19,21–26; paired exercise1 source108–112, full solution4117–4128.

- 7–19 theorem h-b4b77d8a57ae0f1a: 任意正实权重（包括小于1的权重）及非负实预算，真实加权差值索引的有限枚举与成员等价，实际差值张量展开、合法子集双射、真实整数交错组合系数与有限2^d指示式、相等正权重退化为截断二项式。 实际逐坐标floor(L/w_i)给出有限矩形，正权重保证下闭；与旧jIndex桥仅在w_i≥1时使用；复用已验 y_D_expansion，真实加权代价 jCost 与子集权重恰加；配对等权恢复。仅计7–19。
- 21–26 theorem h-a734c8b4b3b129ba: 实际非零组合系数仅在固定宽外带 L−W<jCost≤L 内；预算外无子集、深内全部子集交错和零。真实规则可仅对外带求和。 真实W为全部坐标权重之和，正性控制任意子集；由已验第72章完整交错和零得到内消失，预算外用无可行子集；真实有限外带筛选及组合式。仅计21–26，line28待另证。
- 108–112 exercise h-1c460ef09a6cfd59: 完整配答1：真实张量差值逐维展开、合法子集产生和反推层级、预算等价、真实整数系数指示式、外部与深内消失及非零边带。 全部原题108–112和完整配答4117–4128，由真实 yPlus/yMinus 左右逆、加权预算等价、实际 uRule 与 uCoeff 和两种消失。未计line28奇偶计数或常数精确性。
