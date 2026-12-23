# 第二十五章　循环覆盖的本征线丛与迹配对

上一章可以选择一个全局的有理函数 $x$ 来记所有阶数；底是一条一般的紧曲面时，替代它的应该是局部标架以及它们在交叠中的变换。这里把同样的局部阶数下界缝成几条真正的线丛，而不是只保留最后的维数。在一处具有高重数的分支点上，两个正则本征函数的乘积可能比相应特征空间的生成元多消失一次。这一项由取整的进位决定；与之相对，一对恰好互逆角色的线丛又通过迹严格对偶。

## 25.1　函数的整阶条件怎样粘起来

令 $C$ 为连通紧黎曼曲面，$L$ 为一条全纯线丛，$s$ 为 $L^{\otimes r}$ 的非零全纯截面，$r\ge2$。记其零除子为 $D=\sum_P m_P P$。在 $L$ 的总空间取纤维向量的方程 $v^{\otimes r}=s$：局部若 $e$ 是 $L$ 的标架，$v=y e$，$s=f e^{\otimes r}$，则为 $y^r=f$。在零点照[第二十四章](24_cyclic_covers_and_holomorphic_eigenforms.md)的局部幂模型，补成光滑的正规化曲面 $Y$，记投影 $\pi:Y\to C$；暂不假定 $Y$ 连通。变换 $v\mapsto\zeta v$ 给 $\sigma$。约定 $(\pi_*\mathcal O_Y)^{[j]}$ 表示 $\sigma^*$ 特征值 $\zeta^j$ 的函数层，其中方括号中的标签按模 $r$ 读。

对 $0\le j<r$，令
$$
D_j=\sum_P\lfloor jm_P/r\rfloor\,P,\qquad
A_j=L^{-j}\otimes\mathcal O_C(D_j).
\tag{25.1}
$$
则有本征分解
$$
\pi_*\mathcal O_Y=\bigoplus_{j=0}^{r-1} A_j,
\qquad (\pi_*\mathcal O_Y)^{[j]}\simeq A_j.
\tag{25.2}
$$
这里 $\mathcal O_C(D_j)$ 是允许至多该除子所规定极点的亚纯函数层。

**证明。** 角色投影为 $r^{-1}\sum_{\nu=0}^{r-1}\zeta^{-j\nu}\sigma^{\nu*}$，因此直像分成这些特征空间。用局部 $y$ 除去角色，可把角色 $j$ 的亚纯函数唯一写成 $b(x)y^j$：商为不变亚纯函数，而不变函数在正规化图上可下降，如上一章的 Laurent 级数论证。若 $e$ 换成 $e'=g e$，则 $y'=g^{-1}y$，同一函数的系数变为 $b'=g^j b$，这正是 $L^{-j}$ 的系数变换。在分支点，上一章的 $e_P=r/\gcd(r,m_P)$、$b_P=m_P/\gcd(r,m_P)$ 给出
$$
\operatorname{ord}_{q=0}(b(x)y^j)
=e_P\operatorname{ord}_{P}(b)+j b_P .
$$
故正则等价于 $\operatorname{ord}_{P}(b)\ge-\lfloor jm_P/r\rfloor$。把这个极点许可与刚才的线丛变换合并，得到 (25.2)，包括 $A_0=\mathcal O_C$。

**同一分解的乘法。** 在点 $P$ 取底参数 $t$，写 $f=t^{m_P}u(t)$，$u$ 是全纯单位。$A_j$ 的局部生成元在函数侧为 $b_j=t^{-\lfloor jm_P/r\rfloor}y^j$。对 $0\le j,k<r$，写 $j+k=\ell+ar$（$0\le\ell<r$、$a=0$ 或 $1$）。用 $y^r=f$ 得
$$
b_j b_k=u(t)^a t^{\,\lfloor(j+k)m_P/r\rfloor-\lfloor jm_P/r\rfloor-\lfloor km_P/r\rfloor} b_\ell .
\tag{25.3}
$$
指数只可能是 0 或 1，等于两个分数部分相加时的进位。这给出乘积的准确局部零阶；知道剩余角色 $\ell$ 还不够。若过了 $r$，还要把 $L$ 的标架变换及所乘的截面 $s$ 一起记住，因此全局并不能把全部 $A_j$ 当成一条线丛的普通张量幂。

## 25.2　逆角色的微分正好迹对偶

设 $\omega_C$、$\omega_Y$ 为底和覆盖的全纯余切线丛。把全纯微分按 $\sigma^*$ 的角色分解，则
$$
(\pi_*\omega_Y)^{[-j]}\simeq \omega_C\otimes A_j^\vee .
\tag{25.4}
$$
确实，在局部它们写成 $\pi^*\eta/y^j$；$\eta$ 的系数变换为 $g^{-j}$，正好给分子中的 $L^j$。上一章 (24.4) 要求 $\eta$ 在 $P$ 至少消失 $\lfloor jm_P/r\rfloor$ 阶，所以分子层为 $\omega_C\otimes L^j(-D_j)$，即 (25.4)。

不变全纯微分确实从底拉回：取 $j=0$，局部公式无零阶修正。定义归一化迹 $\operatorname{tr}_0:\pi_*\omega_Y\to\omega_C$ 为先取 $r^{-1}\sum_{\nu}\sigma^{\nu*}$，再沿不变微分的识别下降。于是
$$
\pi_*\mathcal O_Y\otimes\pi_*\omega_Y\longrightarrow\omega_C,
\qquad (g,\theta)\longmapsto \operatorname{tr}_0(g\theta)
\tag{25.5}
$$
给出完美配对，即微分直像同构于函数直像到 $\omega_C$ 的模对偶。证明只要看各本征线：非互逆角色的积经平均为零；对互逆角色，局部的函数与微分生成元可以取
$$
t^{-\lfloor jm_P/r\rfloor}y^j,\qquad
\frac{t^{\lfloor jm_P/r\rfloor}dt}{y^j}.
$$
二者乘积是 $\pi^*dt$，归一化迹正好给 $dt$，没有分支因子留在配对上。这个证明只用当前复曲线的显式覆盖，不把一般有限态射的对偶定理当作已证。它与 [Pardini 的阿贝尔覆盖本征层方法（参见其关于周期映射的文章）](https://www.numdam.org/item/ASNSP_1998_4_26_4_719_0.pdf) 属于同一框架。

## 25.3　维数中有一个不能忽略的零度情形

写 $h=g(C)$，$h^0(F)=\dim_{\mathbb C}H^0(C,F)$。因为 $L^{\otimes r}$ 有零除子 $D$，$r\deg L=\sum_Pm_P$，从而
$$
\deg A_j=-\,\sum_P\{j m_P/r\}.
\tag{25.6}
$$
对 $\omega_C\otimes A_j^\vee$ 使用[第十一章](11_riemann_roch_by_residue_duality.md)的 Riemann–Roch，得到
$$
h^0((\pi_*\omega_Y)^{[-j]})
=h-1+\sum_P\{jm_P/r\}+h^0(A_j).
\tag{25.7}
$$
这里左边是底上该直像层的全局截面维数，等于覆盖上的同角色微分维数。若分数部分的和为正，则 $A_j$ 负度，$h^0(A_j)=0$。若这个和为零，则 $A_j$ 零度，只有当它平凡时才有非零截面：有效零除子若度为零，只能为空，所以非零截面成为全局标架。恰在这一种情形 $h^0(A_j)=1$。若 $Y$ 连通，非零 $j$ 仍不能取到这 1：否则 (25.2) 会给 $Y$ 上一个非零的非常值角色全纯函数，但紧连通曲面的全纯函数只有常数。对 $j=0$，$A_0=\mathcal O_C$ 正好带来这 1，不变微分的维数为 $h$。

**例题 25.1（无分支但角色不同）。** 若 $s$ 处处非零，且 $L$ 在 $\operatorname{Pic}(C)$ 中的阶恰为 $r$，则 $D=0$ 且 $A_j=L^{-j}$。$1\le j<r$ 时这些零度线丛均非平凡，故覆盖上只有一个常值函数方向。每个紧连通分量贡献一个常值，故 $Y$ 确实连通。所有非平凡角色的全纯微分维数为 $h-1$，平凡角色为 $h$，总维数是 $r(h-1)+1$。相反，只知道 $L^{\otimes r}$ 平凡而不知道它的真实阶时，一些非零 $j$ 可以使 $A_j$ 平凡，若漏掉 (25.7) 末项，就会掩盖覆盖不连通的信息。

## 习题

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 取 $r=2$，设 $C$ 亏格为 $h$，截面有 $2d>0$ 个简单零点。求函数和微分的两份本征层、两份全纯微分维数，并核对覆盖是否连通。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 当 $r=3$，$D=2P+Q$ 且 $P\ne Q$ 时，写出 $A_1,A_2$。求 $A_1\otimes A_2\to A_0$ 与 $A_1^{\otimes2}\to A_2$ 的像；分别指出多出的消失次数来自哪里。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 设 $r=4$ 且 $s$ 处处非零。若 $L$ 的阶是 2 而非 4，覆盖有几个连通分量？各角色的全纯微分维数怎样不同于阶为 4 的情形？

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 在一个分支点处 $r=6,m_P=4$，用 $t,y$ 写出角色 $5$ 的函数线与角色 $-5$ 的微分线的生成元，逐个算正规化参数中的零阶，并用其积核对迹配对。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 对 $1\le j<r$，若所有 $jm_P$ 都被 $r$ 整除，证明 $A_j$ 的度为零且 $A_j^{\otimes r}$ 平凡。若覆盖连通，解释为何 $A_j$ 本身反而不可平凡，并计算该微分维数。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十五章)
