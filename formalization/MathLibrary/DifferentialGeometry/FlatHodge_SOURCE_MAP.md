# Exercise 30.1 — actual Euclidean polynomial one-form Hodge Laplacian

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 30 lines 73–77, paired answer 1714–1723, context 7–19. Actual exterior derivative, actual flat dual covariant derivative and signed orthonormal contraction, independently checked negative component Laplacians.

完整原题和配答。实际欧氏平面 wholeDomain、实际光滑坐标函数、P=x²y 与 Q=xy²，以及真实曲线商切空间上的实际 planeForm。真实光滑 chartFunction 表达和 Fréchet 导数严格对应实际 partialD，实际 planeForm 明确等于原题的多项式；由已有严格实际 ExteriorDerivative.plane_exterior_formula 作用于源对象得真实 dα=(y²−x²)dx∧dy。采用实际平坦欧氏 Levi-Civita D 及其真正交坐标标架，以真实一形式/二形式读数在实际光滑场上的导数及 D 的 Leibniz 扣除定义实际对偶协变导数，oneOn_actual 和 twoOn_actual 与实际真切向量的线性/交替映射相等。由真实 D 对坐标基向量的协变导数零算出全部相关成分，再对真正正交标架按(30.1)作带负号插入收缩，严格得到 δ₁(P,Q)=−(∂xP+∂yQ)、δ₂(q dx∧dy)=q_y dx−q_x dy。源算例 δα 的实际光滑函数为−4xy；其真实 dFunction 与坐标一形式严格相合，得到真实 dδα=−4y dx−4x dy。对真实外微分的 q=y²−x²，真实 δ₂ 收缩得到 δdα=2y dx+2x dy。实际相加的 KForm 由两项真正形式逐向量相加并证明 ΔHα=−2y dx−2x dy；独立由 P,Q 的真实二次偏导计算 negativeLaplace 并证明逐分量形式完全相等。正号与原配答一致。非紧欧氏具体题使用正文局部式(30.1)的真实协变收缩，并不声称证明任意闭流形全局积分伴随或Weitzenböck一般公式。

Exact source SHA256: 7bdc41ecf59904c13851c588e0beb5abc91a9d504fdb8ea232f1a3eec4fbfcc7

Exact paired answer SHA256: 4b1ac4d210b39c3004dba7701dc5b44edb3173dd0c10139f6f61247d8abf4d75
