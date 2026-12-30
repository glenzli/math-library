# Exercise 37.5 — actual equal-radius product-sphere quartic tube and homothety

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter37 lines164–168, answer2040–2051, context5–28,109–136. Actual disk mixed fourth moment, actual surface measure product and true six-dimensional homothety, using source (37.4) normal coordinate model.

完整原题及配答：真实法圆盘为EuclideanSpace Fin2的Lebesgue限制测度，复用已验收球对称、二阶矩、实际球面积与体积结果；使用真实复平面正交等距45度旋转及π/4三角函数，证明四次纯矩和混合矩的比例，再以Mathlib真实Haar径向极坐标积分求norm⁴，严格得真实∫z₁²z₂²=πε⁶/24。原37.4明确给定两球面主方向块的Jacobian，实际Fin4块对角矩阵行列式为(1+z₁/R)²(1+z₂/R)²；用真实坐标翻转保测度及实际积分平均消掉所有奇项，实际混合四次矩和二阶矩求精确法盘积分。对既有真实两球表面积测度的实际乘积测度积分，体积三项完全整理，与原题及配答一致。实际六维正交实直积的产品球集合和到它的实际infDist管定义；在原37.4的合法ε<R及法坐标体积表示前提下得到真实体积公式（不冒称另证一般全局换元）。独立证明产品球和真实度量管在λ>0整体位似下等于对应缩放集合，实际六维Haar测度按λ⁶缩放，并对三项代数验证，另以R=1、ε=1/2、λ=2反例验证只改R时因子不成立。

Exact source SHA256: 3299a018b400bb3c097bede52c6156b41a5796a028c023dd8b36773c20dd55ef

Exact paired answer SHA256: f7065a84dad858f05f6b5c85f92d967acd2ead4d0f67de55cfac33e8e6d61e59
