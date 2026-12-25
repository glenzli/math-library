# 第六十四章　Kähler 势与全纯正规坐标

一个 Hermitian 度量总可以在某点通过线性换坐标变成单位矩阵，难的是能不能在全纯坐标中同时消去它的一阶变化。对一般 Hermitian 度量，二次坐标变换只能调节对称的一阶系数，剩下的部分不会听话。Kähler 条件恰好提供了所缺的对称性；这一点也是随后将复杂的微分算子化到某点的平坦计算的理由。

## 64.1　闭的正 $(1,1)$ 形式什么地方更强

设 $Y$ 为复 $n$ 维流形（$n\ge1$）。在全纯坐标 $z_j=x_j+i y_j$ 中，给定 Hermitian 正定系数 $h_{j\bar k}=\overline{h_{k\bar j}}$。相应的实二形式和实 Riemann 度量记作
$$
  \omega=i\sum_{j,k} h_{j\bar k}\,dz_j\wedge d\bar z_k,\qquad
  g(v,w)=2\operatorname{Re}\sum_{j,k}h_{j\bar k}\,dz_j(v)\,\overline{dz_k(w)}
  \quad(v,w\in T_{\mathbb R}Y).
\tag{64.1}
$$
若 $J$ 表示复结构，则 $\omega(v,w)=g(Jv,w)$，可由 $dz_j(Jv)=i\,dz_j(v)$ 直接核对。要求 $d\omega=0$ 时，称 $\omega$ 为 **Kähler 形式**，相应度量为 Kähler 度量。由于 $\partial\omega,\bar\partial\omega$ 的型分别为 $(2,1),(1,2)$，该条件等价于两者都为零。看 $\partial\omega$ 的每对全纯指标，得到
$$
              \partial_{z_a}h_{b\bar k}=\partial_{z_b}h_{a\bar k}
                      \qquad(1\le a,b,k\le n);
\tag{64.2}
$$
反过来该对称性使 $\partial\omega=0$，取复共轭也得 $\bar\partial\omega=0$。

## 64.2　局部势存在，但不是唯一

先不要求 $\omega$ 正定，只设它为实闭 $(1,1)$ 形式。在一张足够小的坐标球内，用光滑 Poincaré 引理取实一形式 $\alpha$ 使 $d\alpha=\omega$：可沿以坐标原点为中心的缩放作径向同伦，或先取复值原形式再取实部。分解为 $\alpha^{1,0}+\alpha^{0,1}$，比较 $(0,2)$ 部分给 $\bar\partial\alpha^{0,1}=0$。[第十章](10_cauchy_green_and_local_dolbeault_exactness.md)的局部 Dolbeault 引理在更小积域上给光滑函数 $f$，使 $\alpha^{0,1}=\bar\partial f$。实性又给 $\alpha^{1,0}=\partial\bar f$。因此
$$
        \omega=\partial\bar\partial f+\bar\partial\partial\bar f
                    =i\partial\bar\partial(2\,\operatorname{Im} f).
\tag{64.3}
$$
令 $\phi=2\,\operatorname{Im} f$，就得到实光滑局部势 $\omega=i\partial\bar\partial\phi$。反过来，该形式自动闭且实；要成为 Kähler 形式，再要求势的 Levi 矩阵正定即可。

两份局部势之差 $u$ 满足 $\partial\bar\partial u=0$。此时 $\partial u$ 的系数全纯，且 $\partial^2u=0$。在小星形积域中，它有全纯原函数 $F$：对 $\partial u=\sum a_j(z)dz_j$，可取 $F(z)=\int_0^1\sum_j z_j a_j(tz)\,dt$，利用 $\partial_k a_j=\partial_j a_k$ 微分后把被积式化为 $\frac{d}{dt}(t\,a_k(tz))$，得到 $\partial F=\partial u$。因 $u$ 为实值，$d(u-2\operatorname{Re}F)=0$，故两个势局部只差全纯函数的实部（常数也可吸收）。这一自由度是局部陈述，不声称紧流形一定存在一份全局势。

## 64.3　为什么二次换坐标恰好足够

给定 Kähler 度量及一点 $p$，先令 $p$ 对应 $z=0$，再经线性全纯换坐标使 $h_{j\bar k}(0)=\delta_{jk}$。记 $C_{ab\bar i}=\partial_{z_a}h_{b\bar i}(0)$，由 (64.2) 对 $a,b$ 对称。取如下局部全纯坐标变换：
$$
                       z_i=w_i-\frac12\sum_{a,b}C_{ab\bar i}\,w_a w_b .
\tag{64.4}
$$
它在零点的导数为恒等矩阵，故由全纯逆函数定理确实给一套局部坐标。新系数为
$$
              h'_{j\bar k}=\sum_{i,l}
                     h_{i\bar l}(z(w))\,
                     \frac{\partial z_i}{\partial w_j}
                     \overline{\frac{\partial z_l}{\partial w_k}} .
$$
在 $0$ 处仍为单位矩阵。对 $w_a$ 微分时，共轭 Jacobian 不变，剩两项为 $C_{aj\bar k}+\partial^2_{w_aw_j}z_k(0)=0$，因为 (64.4) 用的正是对称系数。由 Hermitian 共轭关系，全部 $\bar w_a$ 的一阶导数也为零。这种坐标称为 Kähler 正规坐标；它只消掉一点处的一阶项，不意味着度量在邻域常数，也不消掉二阶曲率。

例如射影 Fubini–Study 形式在标准仿射原点来自 $(2\pi)^{-1}\log(1+\|z\|^2)$；其 Levi 矩阵就是常数倍的单位矩阵加二阶以上的项，故这里只要先线性归一化，已经满足 (64.4) 想达到的效果。

## 习题

<div data-mb-exercise="ch64-ex01">

**练习 64.1。** 在 $\mathbb C^2$ 取 $\phi=|z_1|^2+|z_2|^2+\lambda|z_1z_2|^2$，其中实数 $\lambda\ge0$。求 Levi 矩阵，说明 $i\partial\bar\partial\phi$ 为 Kähler 形式，并核对原点处是否已在正规坐标中。

</div>

<div data-mb-exercise="ch64-ex02">

**练习 64.2。** 在 $\mathbb C^2$ 上设 $\omega=i e^{|z_1|^2}(dz_1\wedge d\bar z_1+dz_2\wedge d\bar z_2)$。说明它对应正定 Hermitian 度量，但在 $z_1\ne0$ 的点附近不 Kähler；为什么在这样的点不可能用全纯坐标同时消掉所有一阶系数？

</div>

<div data-mb-exercise="ch64-ex03">

**练习 64.3。** 说明复维数一时任一 Hermitian 度量都是 Kähler 的。若局部系数 $h(z)=1+z+\bar z+O(|z|^2)$，用 (64.4) 写出一个二次换坐标并直接验证新系数没有一阶项。

</div>

<div data-mb-exercise="ch64-ex04">

**练习 64.4。** 在 $\mathbb P^n$ 标准图原点附近，写出本章规范下的 Fubini–Study 势。用线性变换将其度量矩阵在原点归一为单位矩阵，并解释为何一阶导数已全为零。

</div>

<div data-mb-exercise="ch64-ex05">

**练习 64.5。** 若 $F:Z\to Y$ 为复流形间的全纯映射且 $Y$ 有 Kähler 形式 $\omega$，证明 $F^*\omega$ 闭，并且在一点正定的充要条件是该点 $dF$ 单射。若局部 $\omega=i\partial\bar\partial\phi$，写出拉回的局部势。

</div>

[本章习题解答](SOLUTIONS.md#第六十四章)
