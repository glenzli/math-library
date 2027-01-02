# 第三十七章　圆盘 Möbius 平衡与 Weinstock 不等式

Steklov 问题用内部的调和能量量一张膜，却用边界上的质量归一化。若边界的一段比另一段长，直接用横坐标和纵坐标作试函数，平均值未必为零。我们可以先通过圆盘自同构重新摆放边界质量，让两个坐标同时平衡；然后只需两条试函数就能得到周长归一化上界。真正达到上界时，它们还会反过来辨认出边界质量的具体形状。

## 37.1 加权边界的 Rayleigh 商

在单位圆盘 $D$ 取光滑正权 $w$，边界质量为 $w\,d\theta$，总质量 $L=\int_0^{2\pi}w\,d\theta$。第一正特征值的变分式为
$$
\sigma_1(w)=\inf_{\substack{u\in H^1(D),\ \int_{\partial D}uw\,d\theta=0\\
                           \int_{\partial D}|u|^2w\,d\theta>0}}
  \frac{\int_D|\nabla u|^2\,dA}{\int_{\partial D}|u|^2w\,d\theta}.
\tag{37.1}
$$
常数给零特征值，由零平均排除。给定边界值时，调和延拓能量最小；极小函数满足 $\Delta u=0$ 和 $\partial_\nu u=\sigma_1 w u$。在 Rayleigh 商的 Euler 方程里，零平均约束至多给边界右侧加一个常数倍的 $w$；对整个边界积分，由调和性与零平均知该常数是零。

在平面里，共形映射保持 Dirichlet 能量。若 $\phi:D\to\Omega$ 是到光滑单连通有界域的 Riemann 映射，使用它在光滑边界的延拓，边界长度拉回为 $w(\theta)=|\phi'(e^{i\theta})|$。因此下面的加权圆盘不等式也给出平面域的周长归一化结论。

## 37.2 Möbius 变换的边界质量平衡

对 $a\in D$，取圆盘自同构
$$
\psi_a(z)=\frac{z-a}{1-\bar a z},\qquad
F(a)=L^{-1}\int_{\partial D}\psi_a(z) w(\theta)\,d\theta .
$$
当 $a\to\zeta\in\partial D$ 时，对 $z\ne\zeta$ 有 $\psi_a(z)\to-\zeta$，且 $|\psi_a(z)|=1$。由支配收敛，$F$ 连续延拓到闭圆盘并在边界取值 $F(\zeta)=-\zeta$。若 $F$ 从不为零，归一化 $F/|F|$ 会将绕数为一的边界映射延拓到整个圆盘，这是不可能的：径向收缩圆盘将使其边界映射零同伦。故存在 $a$ 使 $F(a)=0$。

写 $U=\operatorname{Re}\psi_a$，$V=\operatorname{Im}\psi_a$。两者边界加权平均为零，有资格作 (37.1) 的试函数。圆盘自同构保 Dirichlet 能量，所以
$$
\int_D|\nabla U|^2\,dA=\int_D|\nabla V|^2\,dA=\pi .
$$
在边界 $U^2+V^2=1$，相加得
$$
\sigma_1(w)\,L\le2\pi .
\tag{37.2}
$$
这就是加权圆盘版的 Weinstock 不等式。用任意一个 Möbius 变换不够；少了 $F(a)=0$，两个试函数的分母也不能直接相加成 $L$。

## 37.3 Weinstock 不等式的等号条件

若 (37.2) 取等，则两个非负的 Rayleigh 差额分别为零，故 $U,V$ 都满足同一第一特征值的边界方程。在 $|z|=1$ 时，
$$
z\psi_a'(z)=|\psi_a'(z)|\,\psi_a(z),
$$
因为比值 $z\psi_a'/\psi_a=(1-|a|^2)/|1-\bar a z|^2$ 为正实数。取实、虚部即知 $\partial_\nu U=|\psi_a'|U$、$\partial_\nu V=|\psi_a'|V$。由于 $U,V$ 不会同时消失，边界上必有
$$
w=|\psi_a'|/\sigma_1(w).
\tag{37.3}
$$
反过来，若 $w=c|\psi_a'|$，换圆盘坐标为 $\psi_a(z)$ 后，边界质量为常权 $c$。圆盘上的调和 Fourier 模 $r^k\cos(k\theta), r^k\sin(k\theta)$ 的正特征值为 $k/c$，故第一正值为 $1/c$，(37.2) 等号成立。

对光滑平面域的权 $w=|\phi'|$，等号意味着共形映射 $g=\phi\circ\psi_a^{-1}$ 在边界的 $|g'|$ 为常数。其导数在盘内不为零，$\log|g'|$ 调和，边界常数迫使内部常值；开映射定理据此使 $g'$ 为常数。故域必须是圆盘，而圆盘确实取等。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对常权 $w=c$，用分离变量核对所有正特征值及实重数，并验 (37.2)。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 取 $a\in(0,1)$ 和 $w=c|\psi_a'|$，写出 $w(\theta)$ 的显式式子，并证明这个 $a$ 确实使 §37.2 的 $F(a)=0$。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 在平衡论证中，边界值为 $-\zeta$ 的映射为什么不是绕数负一？为什么仅检查 $F(0)$ 是否为零不能代替整个论证？

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 取 $w(\theta)=1+\epsilon\cos2\theta$，$|\epsilon|<1$。无需寻找非零 $a$，用两个坐标作试函数，证明 $\sigma_1(w)\le(1+|\epsilon|/2)^{-1}$。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 半径为 $R$ 的欧氏圆盘用普通边界长度作权。用共形缩放从单位圆盘的结果求其第一正特征值，并计算周长归一化值。

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
