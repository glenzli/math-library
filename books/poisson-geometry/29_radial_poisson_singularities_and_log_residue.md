# 第二十九章　更高阶的孤立零点为什么仍保留一个对数项

把正定二次零改为 $\{x,y\}=r^{2m}u(r^2)$，其中 $m\ge2$、$u(0)>0$，穿孔圆盘的面积不再只按对数增长，靠近原点时还会出现更强的幂次发散。哪些系数是换切口时必然留下的？本章限制在光滑径向括号，先逐项构造一个实际的坐标变换，再用环带面积证明：即使允许非径向的坐标变化，对数项也仍不能消掉。

## 29.1 面积中哪个幂次正好无法原样积分

记 $s=r^2=x^2+y^2$，$a(s)=1/u(s)$，用与[第二十八章](28_isolated_elliptic_poisson_zero_and_log_area.md)相同的叶形式约定，有
$$
\omega_a=a(r^2)\,\frac{dx\wedge dy}{r^{2m}}
=\frac{a(s)}{2s^m}\,ds\wedge d\theta .
\tag{29.1}
$$
这里 $a$ 光滑且在零附近为正。写 $a_j=a^{(j)}(0)/j!$，特别记 $a_0=a(0)$、$\rho=a_{m-1}$。在零附近可写成
$$
a(s)=a_0+\sum_{j=1}^{m-2}a_js^j+\rho s^{m-1}+s^m R(s),
\tag{29.2}
$$
其中 $R$ 光滑，$m=2$ 时中间的和为空。在 $a(s)/s^m$ 中，只有 $\rho s^{-1}$ 积分时给 $\rho\log s$；其他极点项积分后仍是固定幂，最后的光滑项则直接可积。将 $\rho$ 称为**对数留数**，取这个归一化以后，整圈的面积中对应 $2\pi\rho\log(1/\varepsilon)$，其中 $\varepsilon$ 是半径，不是 $s$ 的阈值。

**定理 29.1（保留首幂与对数项的径向正规形）。** 存在在原点切于恒等的光滑径向微分同胚，将 $\omega_a$ 化为
$$
\omega_{\rm nf}
=\frac{a_0+\rho s^{m-1}}{2s^m}\,ds\wedge d\theta
=\left(\frac{a_0}{r^{2m}}+\frac{\rho}{r^2}\right)dx\wedge dy.
\tag{29.3}
$$
这在正则部分是辛同构，反向对应的光滑 Poisson 张量在原点也满足同一等价关系。

**证明。** 令 $a_*=a_0+\rho s^{m-1}$，$a_t=a_*+t(a-a_*)$。缩小邻域可使 $a_t>0$ 对所有 $0\le t\le1$ 成立。去掉已决定保留的两项后，取
$$
F(s)=\sum_{j=1}^{m-2}\frac{a_j}{j-m+1}s^{j-m+1}+\int_0^s R(q)\,dq .
$$
这里分母无零，且 $F'(s)=(a(s)-a_*(s))/s^m$。故 $\omega_t=a_t(2s^m)^{-1}ds\wedge d\theta$ 满足 $\partial_t\omega_t=d(F\,d\theta/2)$。在 $s,\theta$ 坐标中解收缩方程，取 $X_t=-(s^mF/a_t)\partial_s$。在直角坐标中，这就是
$$
X_t=-\frac{s^{m-1}F(s)}{2a_t(s)}(x\partial_x+y\partial_y).
\tag{29.4}
$$
虽然 $F$ 可能含负幂，但 $s^{m-1}F(s)=\sum_{j=1}^{m-2} a_js^j/(j-m+1)+s^{m-1}\int_0^sR$ 光滑且在零为零，所以 $X_t$ 光滑并至少为 $O(r^3)$。它的流在充分小邻域定义到时间一，保持径向，且原点的一阶微分为恒等。在穿孔邻域用 Moser 的含时拉回公式，$\iota_{X_t}\omega_t=-F\,d\theta/2$ 给 $\frac{d}{dt}\Phi_t^*\omega_t=0$。所以 $\Phi_1^*\omega_a=\omega_{\rm nf}$。反过来，正规形对应的双向量系数为 $s^m/(a_0+\rho s^{m-1})$，在原点光滑；光滑拉回关系因已在穿孔邻域成立，也延伸到零点。

## 29.2 留数不依赖切口是否圆形

**命题 29.2（对数留数的几何读取）。** 对固定外半径 $r_0$，面积积分 $\int_{\varepsilon<r<r_0}\omega_a$ 的发散由有限多个负幂和 $2\pi\rho\log(1/\varepsilon)$ 组成，其余部分有界。将内外圆盘换成相同光滑坐标图里的圆盘（在原图里不一定是圆），对数项的系数不变。

**证明。** 由 (29.2) 得
$$
\omega_a=
\left(\sum_{j=0}^{m-2}a_j r^{2j-2m+1}+\frac{\rho}{r}
+rR(r^2)\right)dr\wedge d\theta.
\tag{29.5}
$$
径向原函数由有限负幂、$\rho\log r$ 与在零光滑有界的项组成。对圆环直接代上下限，即得第一句。

任取定向光滑坐标变换 $\psi$ 固定原点。看旧坐标内新坐标圆盘的边界。沿旧坐标单位方向 $v(\theta)=(\cos\theta,\sin\theta)$，它的方程是
$$
\|\psi(rv(\theta))\|
=r\,L(r,\theta)=\varepsilon ,
$$
其中 $L$ 可延拓为零附近的光滑正函数：对右边的比值，用 $\psi(rv)/r=\int_0^1 D\psi(\tau rv)v\,d\tau$，其在零的值非零。$rL(r,\theta)$ 在零处的径向导数严格为正，且角度在紧圆上，所以逆函数定理可一致使用。旧半径变成 $r=\varepsilon\,b(\varepsilon,\theta)$，其中 $b$ 光滑且正。外边界若一开始也这样取，只给与 $\varepsilon$ 无关的固定有限项。

现在，在 (29.5) 的原函数里代入 $\varepsilon b(\varepsilon,\theta)$：负幂项是 $\varepsilon^{-k}$ 乘一个关于 $\varepsilon,\theta$ 的光滑函数，对它作到足够阶的 Taylor 展开只产生有限多个负幂及有界项，不可能制造对数。对数项则为 $\rho\log\varepsilon+\rho\log b$，第二项一致有界。经过角积分，内边界留给面积的对数系数仍恰为 $2\pi\rho$。有限幂与对数的增长层次不同，因此这个系数能从面积渐近式唯一辨认。

## 29.3 哪些量可以缩放，哪些不行

对角径向伸缩 $\psi_\mu(z)=\mu z$（$\mu>0$），有
$$
\psi_\mu^*\left(\frac{dx\wedge dy}{r^{2m}}\right)
=\mu^{2-2m}\frac{dx\wedge dy}{r^{2m}},\qquad
\psi_\mu^*\left(\frac{dx\wedge dy}{r^2}\right)
=\frac{dx\wedge dy}{r^2}.
$$
只要 $m>1$，调 $\mu$ 就能改变正的 $a_0$ 到任意同号值，而 $\rho$ 不变。反过来，Poisson 双向量系数的消失阶 $2m$ 由局部可逆换坐标及非零 Jacobian 保持，$\rho$ 已由命题 29.2 证明不依赖任何正向坐标。这和定理 29.1 一起表明：在本章研究的**光滑径向正系数胚**之中，两个胚在保定向局部微分同胚下等价，当且仅当 $m,\rho$ 相同。等价变换不一定保留径向标架，但充分性甚至可用径向变换实现。对 $m=1$，同一个缩放因子变成一，正是上一章首项系数也不能改变的情形。对没有径向假设的高阶孤立零点，本章没有给出完整分类。

**例题 29.3。** 取 $m=2$、$\{x,y\}=r^4(1+\lambda r^2)$。在小邻域括号的符号为正，且 $a(s)=(1+\lambda s)^{-1}$ 的一次系数为 $-\lambda$。所以即使不同 $\lambda$ 的括号有相同的四阶首项，也不能用高阶换元把它们互相化去：它们的环带对数留数不同。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 当 $m=2$ 且 $a(s)=1+\rho s+\kappa s^2$ 时，写出定理 29.1 用的 $F$ 和径向向量场。由积分直接求环带面积的两个发散项，并解释 $\kappa$ 为什么不出现在其中。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 取 $m=3$、$a(s)=2+3s-5s^2+7s^3$。写出正规形、$F$ 和 (29.4) 中乘在 $x\partial_x+y\partial_y$ 前的光滑系数；再求面积渐近式中的两个幂项和对数项。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 在 $m=3$、同一个 $\rho$ 的两种正规形中，第一种 $a_0=32$，第二种 $a_0=2$。求一个径向伸缩使第一种叶形式拉回为第二种，并说明这个伸缩为何不能改变另一对具有不同 $\rho$ 的正规形的留数。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 设 $m=2$，考察 $f=r^4(1+\lambda r^2+\nu r^4)$。在小邻域内这给正系数径向 Poisson 胚。比较改变 $\lambda$ 与只改变 $\nu$ 的情形：哪些改动可用切于恒等的微分同胚消去，哪些在任何正向坐标下都不能消去？

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 对 $m=2$ 的正规形，将内圆 $r=\varepsilon$ 改为椭圆 $A^2x^2+B^2y^2=\varepsilon^2$（$A,B>0$），外圆固定。在旧圆极坐标中直接算面积的 $\varepsilon^{-2}$ 项和对数项，验证前者改变而后者不变。

</div>
