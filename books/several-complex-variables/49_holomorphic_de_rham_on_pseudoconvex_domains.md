# 第四十九章　为什么有的域可以只用全纯形式计算 de Rham 类

在 $\mathbb C^*$ 上，$\mathrm dz/z$ 用全纯系数记录了绕原点的非零积分。但一个任意给出的闭微分形式通常同时含有 $\mathrm dz$ 和 $\mathrm d\bar z$，也没有理由已写成全纯系数。上一章使正的反全纯次数可以用 $\bar\partial$ 消去。这里把这一消去依次用于一个闭形式，最后只剩全纯部分，并检查这一步没有造出虚假的新类。

## 49.1　两个复形与同一个外微分

设 $D\subset\mathbb C^n$ 为域。记 $A^k(D;\mathbb C)$ 为复值光滑 $k$ 形式，按坐标类型分解
$$
 A^k(D;\mathbb C)=\bigoplus_{p+q=k}A^{p,q}(D),\qquad d=\partial+\bar\partial.
$$
把最高次数以外的空间取为零。$\partial$ 使 $p$ 加一、$\bar\partial$ 使 $q$ 加一；$d^2=0$ 按类型展开给 $\partial^2=\bar\partial^2=0$ 与 $\partial\bar\partial+\bar\partial\partial=0$。用
$$
 H^k_{\mathrm{dR}}(D;\mathbb C)
 =\ker(d:A^k(D;\mathbb C)\to A^{k+1}(D;\mathbb C))/
        dA^{k-1}(D;\mathbb C)
$$
记光滑 de Rham 上同调，负次数的空间取零。

设 $\Omega^k_{\mathrm{hol}}(D)$ 是系数全纯的 $(k,0)$ 形式的空间，$k>n$ 时取零。它的 $\bar\partial$ 自动为零，因此 $d=\partial$，且求导后的系数仍全纯。这给**全纯 de Rham 复形**，记其上同调为 $H^k_{\mathrm{hol,dR}}(D)$。将全纯 $k$ 形式视为光滑 $k$ 形式与 $d$ 交换，故诱导自然映射
$$
  H^k_{\mathrm{hol,dR}}(D)\longrightarrow H^k_{\mathrm{dR}}(D;\mathbb C).
\tag{49.1}
$$

## 49.2　从反全纯次数最高的项开始

**定理 49.1。** 若 $D$ 拟凸，则 (49.1) 在每个非负次数都是同构。

**证明满射。** 给定闭的光滑 $k$ 形式 $\omega$，把它按类型写开。若它的最低非零全纯次数是 $p$，其对应项为 $\omega^{p,q}$，$q=k-p$。当 $q>0$ 时，$d\omega$ 的 $(p,q+1)$ 项只能来自 $\bar\partial\omega^{p,q}$，因为另外可能的来源 $\partial\omega^{p-1,q+1}$ 不存在。因此 $\bar\partial\omega^{p,q}=0$（即使 $q=n$ 也成立，此时目标空间为零）。由上一章拟凸域上 Dolbeault 上同调的消失，有 $\beta^{p,q-1}$ 使 $\bar\partial\beta^{p,q-1}=\omega^{p,q}$。把 $\omega$ 换成 $\omega-d\beta^{p,q-1}$，正好消去这一项，附带的 $\partial\beta$ 只在更高全纯次数出现。

总次数固定，次数只可能在 $0,\ldots,n$ 间，所以有限步后剩下零或只有 $(k,0)$ 项。后者仍闭，因此 $\bar\partial$ 为零、系数全纯。所有更改都减去 $d$ 的像，故原类有全纯代表。这也覆盖 $k=0$（本来只有 $(0,0)$ 项）及 $k>n$（没有 $(k,0)$ 项，所以剩零）。$\square$

**证明单射。** 设全纯闭 $k$ 形式 $\omega=d\eta$，其中 $\eta$ 是光滑的 $(k-1)$ 次形式。$k=0$ 时光滑与全纯复形都没有负次原形式，核为零；$k>n$ 时源本来为零。对其余情况，消去 $\eta$ 的高反全纯次项：当它的最低全纯次数项为 $\eta^{p,q}$ 且 $q>0$ 时，$d\eta$ 的 $(p,q+1)$ 项为零，因为 $d\eta=\omega$ 是纯 $(k,0)$，同时没有更低的全纯次数项可贡献。因此 $\bar\partial\eta^{p,q}=0$，可写为 $\bar\partial\gamma^{p,q-1}$。从 $\eta$ 中减去 $d\gamma^{p,q-1}$，消去该项而不改变 $d\eta$。有限步后剩 $\eta'$ 为零或纯 $(k-1,0)$。由 $d\eta'=\omega$，其 $(k-1,1)$ 部分为零，即 $\bar\partial\eta'=0$，故 $\eta'$ 全纯。于是原来的精确性已经有全纯原形式见证。$\square$

满射和单射的两次消去针对的是不同对象：前者改变闭形式自己的代表，后者改变给定的原形式。因此同构不等于说给每个类选出了唯一的全纯代表；不同代表仍可相差一个全纯精确形式。特别地，拟凸域的复系数光滑 de Rham 上同调在次数大于 $n$ 时全为零，即使底空间的实维数是 $2n$。

## 49.3　可由全纯形式直接读出的环路

在 $D=(\mathbb C^*)^2$，取 $\omega_1=\mathrm dz_1/z_1$、$\omega_2=\mathrm dz_2/z_2$。沿第一条单位坐标圈 $(e^{it},1)$ 积分，读得 $\int\omega_1=2\pi i$、$\int\omega_2=0$；沿第二条则交换这两个读数。因此它们给两个独立的一次类。乘积 $\omega_1\wedge\omega_2$ 在定向实环面 $\{(e^{it},e^{is})\}$ 上的积分为 $(2\pi i)^2$，所以也不是光滑精确形式，否则 Stokes 定理给零。这里不需要先把所有闭形式分类，环路和环面的积分已经区分出一批确实非零的类；定理 49.1 解释为何在拟凸域上可以系统地用这种全纯形式作为代表。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 在 $\mathbb C^n$ 上，对闭的全纯 $k$ 形式 $\omega$（$k>0$），定义
$$
 B\omega(z)=\int_0^1 t^{k-1}\iota_z\omega(tz)\,\mathrm dt,
$$
其中缩并只在 $\omega(tz)$ 的楔基上以常向量 $z$ 取值，未把整个微分形式再拉回一次。证明 $d B\omega=\omega$。若 $n\ge2$，计算 $\omega=z_1\,\mathrm dz_1\wedge\mathrm dz_2$ 的对应原形式。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 在 $\mathbb C^*$ 上，用 Laurent 展开证明 $H^1_{\mathrm{hol,dR}}(\mathbb C^*)$ 由 $[\mathrm dz/z]$ 张成且一维。说明逐项构造出的原函数在任意闭圆环上仍收敛。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 若 $D=(\mathbb C^*)^3$，对 $1\le i<j\le3$，证明 $[(\mathrm dz_i/z_i)\wedge(\mathrm dz_j/z_j)]$ 三个二次类线性无关。用三个坐标实环面分别测试，余下一个复坐标恒为 $1$。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 设 $D=\mathbb C^2\setminus\{0\}$。证明它的全纯 de Rham 复形在三次处为零，却有非零的三次光滑 de Rham 类。提示：在实坐标 $x\in\mathbb R^4\setminus\{0\}$ 中，考虑把欧氏四维体积形式用向量场 $x/\|x\|_2^4$ 作缩并。这个例子不满足定理的哪一项假设？

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 对 $\mathbb C^*$ 上的光滑闭一形式 $d(|z|^2)+\mathrm dz/z$，按证明中的消去步骤求全纯代表。若把所选的 $\bar\partial$ 原函数加一个全纯函数，代表的上同调类怎样变化？

</div>

[本章习题解答](SOLUTIONS.md#第四十九章)
