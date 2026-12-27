# #h-50b7f40983034069 Jacobi 双边 Laurent 递推与一致绝对收敛

固定实数 $0<q<1$，定义 $a_n=(-1)^n q^{n(n-1)/2}$，其中 $n\in\mathbb Z$，所有幂的指数均为整数。

定理 #h-1e708c358aac944d（双边递推的解）：对于 $c:\mathbb Z\to\mathbb C$，以下等价：
$$
\forall n\in\mathbb Z,\quad q^n c_n=-c_{n+1}
\qquad\Longleftrightarrow\qquad
\forall n\in\mathbb Z,\quad c_n=c_0 a_n.
$$

证明：由 $T(n)=n(n-1)/2$ 得 $T(n+1)=T(n)+n$，故 $a_{n+1}=-q^n a_n$ 且 $a_0=1$。正向沿自然数递推；负向由 $q^n\ne0$ 严格逆推。反向直接代入。

定理 #h-2305b8163789bcfc（紧环带绝对一致收敛）：对 $0<r\le R$，存在非负可求和的实函数 $M:\mathbb Z\to\mathbb R$，使每个整数 $n$ 和满足 $r\le|z|\le R$ 的复数 $z$ 都有 $|a_nz^n|\le M(n)$。因此由任意有限指标集构成的部分和网，及相应绝对值部分和网，均在该闭环带上一致收敛到各自的双边和。

证明：记 $w_s(n)=q^{T(n)}s^n$（$s>0$）。正向比值为 $w_s(n+1)/w_s(n)=sq^n$，负向比值为 $w_s(-n-1)/w_s(-n)=s^{-1}q^{n+1}$，两者趋零，由 Mathlib 的比值判别得两边均可求和。对 $n\ge0$ 可用 $w_R(n)$ 控制；对 $n<0$ 可用 $w_r(n)$ 控制。取 $M(n)=w_R(n)+w_r(n)$，再应用 Weierstrass 一致求和判别。证明也涵盖退化闭环带 $r=R$。

利用 @h-1e708c358aac944d 及整数重新编号，附带得到双边和 $L_q(z)=\sum_{n\in\mathbb Z}a_nz^n$ 满足 $L_q(qz)=-z^{-1}L_q(z)$（$z\ne0$）。这是由级数本身验证的移位关系；并未假设该级数等于 Jacobi 的无限乘积。

来源：《特殊函数》第七十八章 78.1 中给出的递推解和绝对一致收敛。此处不声称已经从无限乘积导出 Laurent 系数递推、不确定 $c_0$，也不声称 Jacobi 三重积、Durfee 分拆恒等式、theta 乘积和零点已经形式化。
