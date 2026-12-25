# 第八十八章　连续势的比较原理与最大多重次调和函数

光滑比较原理的证明依靠 Stokes 定理及边界法向。然而对两个连续势而言，它们的比较集 $\{u<v\}$ 可能有极不规则的边界，不能直接在那里计算微分形式。上一章已经定义连续势的 Monge–Ampère 测度，并证明在局部一致逼近下的稳定性。本章的核心是先在具有正间隔的比较集之间加入光滑正则水平集，再令间隔趋于零。最后把得到的质量比较用于刻画一种类似调和函数的局部最大性质。

## 88.1　隔开边界的连续比较集

**定理 88.1（连续势积分比较）。** 设 $D\subset\mathbb C^n$ 为有界域，$u,v$ 为有限连续 psh 函数，并且对每个 $p\in\partial D$ 有
$$
                   \limsup_{z\to p,\ z\in D}(v(z)-u(z))\le0.
\tag{88.1}
$$
则
$$
          \int_{\{u<v\}}\mathrm{MA}(v)
                         \le\int_{\{u<v\}}\mathrm{MA}(u).
\tag{88.2}
$$
这里积分允许为无穷大；并不要求 $u,v$ 延拓到闭包。

**证明。** 固定 $t>0$，定义开集 $A_s=\{v-u>s\}$（$s>0$）和闭于 $D$ 的集合 $F=\{v-u\ge t/2\}$。由 (88.1)，$F$ 紧含于 $D$：否则从 $F$ 中可取序列趋向边界点，违背边界上极限条件。取开集 $W\Subset D$ 包含 $F$，并在 $\overline W$ 的固定邻域内对 $u,v$ 分别作光滑 psh 卷积逼近 $u_k,v_k$；它们在 $\overline W$ 上一致收敛。

当 $k$ 足够大时，$\sup_{\overline W}|(v_k-u_k)-(v-u)|<t/8$。由 Sard 定理，可选 $s_k\in(7t/8,9t/8)$ 是光滑函数 $v_k-u_k$ 在 $W$ 上的正则值。令 $E_k=\{z\in W:v_k(z)-u_k(z)>s_k\}$，于是
$$
                  A_{2t}\subset E_k\subset F\subset W.
\tag{88.3}
$$
第一条包含利用 $v-u>2t$ 及误差上界；第二条利用 $s_k>7t/8$，故 $v-u>3t/4$。因此 $E_k$ 相对紧于 $W$，其边界是光滑正则水平面（若为空，积分视为零）。把第八十四章 (84.4) 用于 $u_k+s_k,v_k$ 在 $W$ 中的比较集，平移常数不影响 Monge–Ampère 测度，得到
$$
                     \int_{E_k}\mathrm{MA}(v_k)
                         \le\int_{E_k}\mathrm{MA}(u_k).
\tag{88.4}
$$

第八十七章给出两列测度在 $W$ 上对紧支撑连续测试函数的弱收敛。对此类局部弱收敛，开集的质量不超过逼近质量的下极限，紧集的质量不小于逼近质量的上极限。确实，开集的下界可对其中任意紧子集选支撑于开集的连续截断函数，介于 $0$ 和 $1$ 并在该紧子集等于 $1$，由内正则性取上确界；紧集的上界可选相对紧开邻域中的连续截断函数，等于 $1$ 于紧集，再由外正则性缩小邻域。

因此由 (88.3)–(88.4) 得
$$
 \begin{aligned}
 \mathrm{MA}(v)(A_{2t})
 &\le\liminf_k\mathrm{MA}(v_k)(E_k)
  \le\limsup_k\mathrm{MA}(u_k)(E_k)\\
 &\le\mathrm{MA}(u)(F)\le\mathrm{MA}(u)(\{u<v\}).
 \end{aligned}
$$
令 $t\downarrow0$，$A_{2t}$ 单调增至 $\{u<v\}$，由测度的从下连续性即得 (88.2)。证毕。

## 88.2　局部最大性

称连续 psh 函数 $u$ 在 $D$ 上是**最大多重次调和函数**，若每个域 $G\Subset D$ 以及每个连续 psh 函数 $v$ 于 $G$，满足 $\limsup_{z\to p,\ z\in G}(v(z)-u(z))\le0$ 对所有 $p\in\partial G$ 成立时，必有 $v\le u$ 于 $G$。

**命题 88.2。** 连续 psh 函数 $u$ 若 $\mathrm{MA}(u)=0$ 于 $D$，则 $u$ 具有上述最大性。

**证明。** 固定 $G,v$，取 $M>\sup_G\|z\|^2$，令 $v_\eta=v+\eta(\|z\|^2-M)$，$\eta>0$。这是连续 psh，且边界条件仍成立。由第八十七章混合测度的二项式展开，各项非负，故 $\mathrm{MA}(v_\eta)\ge\eta^n\beta^n$。若 $E_\eta=\{u<v_\eta\}$ 非空，连续性使其为非空开集，有严格正的 $\beta^n$ 体积；但定理 88.1 给
$$
        0<\eta^n\int_{E_\eta}\beta^n
           \le\int_{E_\eta}\mathrm{MA}(v_\eta)
           \le\int_{E_\eta}\mathrm{MA}(u)=0,
$$
矛盾。故 $v_\eta\le u$，令 $\eta\downarrow0$，得到 $v\le u$。证毕。

## 88.3　光滑势的反向推论与唯一性

若 $u$ 光滑 psh 且具有最大性，则 $\mathrm{MA}(u)=0$。否则由 (84.2) 的连续非负密度，存在一点 $a$ 使 $H_u(a)$ 正定，从而某个闭球 $\overline B(a,r)\subset D$ 上有 $H_u\ge\lambda I$，$\lambda>0$。取 $0<\eta<\lambda$，函数
$$
                   v(z)=u(z)+\eta(r^2-\|z-a\|^2)
$$
在球内光滑 psh，边界等于 $u$，而内部严格大于 $u$，违反最大性。这样在光滑类别中得到了真正的等价。连续但不光滑的反向命题尚未由此证明。

尤其若两个连续 psh 函数有零 Monge–Ampère 测度，并且在同一个有界域的边界具有相同的有限连续延拓值，则将上面的最大性证明（它直接对该有界域成立）用于两个函数，双向比较即得相等。这是齐次方程的唯一性结果；并不是任意边界数据的存在性定理。

## 习题

<div data-mb-exercise="ch88-ex01">

**练习 88.1。** 在一维单位圆盘上，取 $u=|z|^2-1$ 和 $v=0$。分别求两者在 $\{u<v\}$ 上的 Monge–Ampère 质量，验证 (88.2)。

</div>

<div data-mb-exercise="ch88-ex02">

**练习 88.2。** 不要求 $u$ 或 $v$ 可延拓到 $\overline D$，仅用 (88.1) 证明 $\{v-u\ge s\}\Subset D$（$s>0$）。

</div>

<div data-mb-exercise="ch88-ex03">

**练习 88.3。** 设 $n\ge2$。证明函数 $u(z)=|z_1|$ 在 $\mathbb C^n$ 上具有最大多重次调和性质。说明这与严格凸函数的实变量最大性直觉为何不冲突。

</div>

<div data-mb-exercise="ch88-ex04">

**练习 88.4。** 设 $u(z)=\sum_{j=1}^n a_j|z_j|^2$，$a_j\ge0$，判定它何时在 $\mathbb C^n$ 上为最大 psh；若不是，构造单位球中的反例比较函数。

</div>

<div data-mb-exercise="ch88-ex05">

**练习 88.5。** 设 $u,v$ 连续 psh 于有界域 $D$，$u-v$ 的边界极限为零，且 $\mathrm{MA}(u)=\mathrm{MA}(v)=0$。证明 $u=v$；只令边界上的 $v-u$ 的上极限非正时，仍能得到什么结论？

</div>

[本章习题解答](SOLUTIONS.md#第八十八章)
