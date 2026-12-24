# 第三十二章　Adams 运算与 Chern 特征的次数权重

上一章利用外幂、对称幂的根列表计算整数 Chern 类。还可以利用外幂的 Newton 多项式构造一种有趣的虚丛运算，使每个形式线根被送到它的整数张量幂，但整个丛的秩不随该整数而改变。这就是 Adams 运算。与直接对丛取张量幂不同，它在 Chern 特征的每个次数上呈现一个单独的幂次权重，从而能将不同的特征次数分离。本章证明 Newton 多项式的整性和 Adams 运算的基本环性质，明确分裂原理输入，再说明如何在有理 K 群中读出次数权重及 Riemann–Roch 的指数多项式。

## 32.1　Newton 定义与整系数

设 $X$ 为有限 CW 空间，$K^0(X)$ 为复向量丛的 Grothendieck 环，直和给加法，张量积给乘法。给定实际复丛 $E$，令
$$
\lambda_{-t}(E)=\sum_{j\ge0}(-1)^j[\Lambda^j E]t^j
$$
（超过秩的项为零）。它的常数项为一，故在 $K^0(X)[[t]]$ 有形式逆。

**定义 32.1（Adams 运算的 Newton 构造）。** 用形式级数等式
$$
\sum_{m\ge1}\psi^m(E)t^m
=-t\frac{d}{dt}\lambda_{-t}(E)\cdot
\lambda_{-t}(E)^{-1}
\tag{32.1}
$$
定义 $m$ 次运算 $\psi^m(E)\in K^0(X)$。

这里不必实际使用带有分母的形式对数；右边为导数乘单位级数的形式逆，所有系数通过整数加减与乘法递归得到。

**命题 32.1（前三个 Newton 多项式）。** 令 $E$ 的虚类简记为 $e$，则
$$
\psi^1(E)=e,\qquad
\psi^2(E)=e^2-2[\Lambda^2E],\qquad
\psi^3(E)=e^3-3e[\Lambda^2E]+3[\Lambda^3E].
\tag{32.2}
$$

**证明。** 写 $\lambda_{-t}=1-et+ut^2-vt^3+\cdots$，其中 $u=[\Lambda^2E],v=[\Lambda^3E]$，并将 (32.1) 两边乘 $\lambda_{-t}$：
$$
\lambda_{-t}\sum_{m\ge1}\psi^m t^m
=et-2ut^2+3vt^3+\cdots.
$$
比较一次项得 $\psi^1=e$；二次项得 $\psi^2-e\psi^1=-2u$；三次项得 $\psi^3-e\psi^2+u\psi^1=3v$。顺次代入得到 (32.2)。更高次数同样从常数项为一的等式递归，无除法。证毕。

若 $L$ 为线丛，$\lambda_{-t}(L)=1-[L]t$，故
$$
\psi^m(L)=[L]^m=[L^{\otimes m}].
\tag{32.3}
$$

## 32.2　分裂原理与环运算

这里采用复 K 理论的标准分裂原理：对有限 CW 空间上的有限多个复向量丛，取适当的复旗丛或迭代射影丛拉回，可以使它们分裂成复线丛的直和（在连续向量丛意义下），且拉回在 $K^0$ 中单射。这是复 K 理论射影丛定理的推论，作为外部输入。普通整数上同调的相应分裂原理已在前面用于 Chern 类。

**定理 32.2（Adams 运算的环性质）。** $\psi^m$ 对直和可加，对张量积可乘，并延拓为 $K^0(X)$ 上的保单位环端同态。对正整数 $m,n$，
$$
\psi^m\psi^n=\psi^{mn}.
\tag{32.4}
$$

**证明。** 外幂的直和公式给 $\lambda_{-t}(E\oplus F)=\lambda_{-t}(E)\lambda_{-t}(F)$。对乘积作形式导数，再分别乘两因子的逆，(32.1) 右侧变成两个各自右侧之和，因此 $\psi^m(E\oplus F)=\psi^m(E)+\psi^m(F)$。这保证它唯一延拓为 Grothendieck 加法群上的同态。
进一步在适当旗丛上同时分裂 $E,F$ 为线丛 $\bigoplus_i L_i,\bigoplus_j M_j$。由加法性和 (32.3)，
$$
\psi^m(E)=\sum_i[L_i]^m,\qquad
\psi^m(E\otimes F)=\sum_{i,j}([L_i][M_j])^m.
$$
后一个恰等于 $\psi^m(E)\psi^m(F)$。K 理论分裂拉回单射，故等式下降到原空间；对虚丛再由加法群完成扩展。平凡线丛送自身，所以保单位。同理在分裂空间上应有
$$
\psi^m(\psi^n(E))=\sum_i[L_i]^{mn}=\psi^{mn}(E).
$$
再次利用拉回单射与加法完成，得到 (32.4)。证毕。

对实际秩 $r$ 的 $E$，分裂公式还直接给 $\operatorname{rank}\psi^m(E)=r$（虚秩）。这正体现与整个张量幂 $E^{\otimes m}$ 的差异：后者秩是 $r^m$。

## 32.3　Chern 类与特征的幂次权重

写 Chern 特征的齐次分量为 $\operatorname{ch}_j$，位于普通上同调次数 $2j$。虚丛的 Chern 特征按加法延拓，总 Chern 类按虚丛差的可逆乘积延拓。

**定理 32.3（Adams 运算的次数缩放）。** 对任意虚复丛 $u\in K^0(X)$，
$$
\operatorname{ch}_j(\psi^m u)=m^j\operatorname{ch}_j(u)
\qquad(j\ge0),
\tag{32.5}
$$
且对 Chern 类有整数系数恒等式
$$
c_j(\psi^m u)=m^j c_j(u).
\tag{32.6}
$$

**证明。** 对实际丛 $E$ 分裂为线丛 $L_i$ 后，记根为 $x_i$，则 $\psi^m(E)$ 在分裂空间上是 $\sum_i[L_i^{\otimes m}]$，其形式 Chern 根为 $mx_i$。因此
$$
\operatorname{ch}(\psi^m E)=\sum_i e^{mx_i},\qquad
c(\psi^m E)=\prod_i(1+mx_i).
$$
Chern 特征根次数 $j$ 的部分乘 $m^j$，第 $j$ Chern 类是 $j$ 次齐次根多项式也乘 $m^j$。因普通上同调分裂拉回单射，上述等式分别在有理和整数上同调中下降。对虚丛 $E-F$，第一式由 Chern 特征加法性得到；第二式用
$$
c_t(E-F)=c_t(E)/c_t(F),\qquad c_t(E)=\sum_j c_j(E)t^j
$$
及 $\psi^m$ 的加法性，得到 $c_t(\psi^m(E-F))=c_{mt}(E)/c_{mt}(F)=c_{mt}(E-F)$。比较系数即得 (32.6)。证毕。

特别地，第一 Chern 类乘 $m$、第二 Chern 类乘 $m^2$；并不是像对称幂那样出现秩和组合权重的混合项。

## 32.4　有理次数分离与指数多项式

**推论 32.4（有限次 Chern 特征的分离）。** 对有限维 CW 空间 $X$，设最高可能非零的 Chern 特征次数为 $d$。给定 $u\in K^0(X)$，则其各次 Chern 特征可以由 $d+1$ 个不同正整数 $m=1,\ldots,d+1$ 下的 $\operatorname{ch}(\psi^m u)$ 的有理线性组合分别恢复。

**证明。** 取 (32.5) 的各次之和，得
$$
\operatorname{ch}(\psi^m u)=\sum_{j=0}^d m^j\operatorname{ch}_j(u),
$$
视为 $m$ 的一个取值于有理上同调向量空间的多项式。给定 $d+1$ 个互异的 $m$，其 Vandermonde 矩阵在有理数域上可逆，故各系数可由这 $d+1$ 次值作有理线性组合唯一求得。证毕。

综合已知的有限 CW 复 K 理论有理 Chern 特征同构，这个权重关系甚至可以理解为有理 K 群的分次本征空间分解。这需要额外的有理 K 理论定理；上面的推论仅证明特征类层面的分离，不断言整数 K 群具有同样的直和分解。

**定理 32.5（Adams 运算的 RR 多项式）。** 若 $X$ 为光滑复射影簇，$E$ 是全纯向量丛，Newton 公式在全纯虚丛中定义 $\psi^m(E)$（将 $\lambda$ 与张量运算用于全纯丛），则
$$
\chi(X,\psi^m(E))
=\sum_{j=0}^{d}m^j\int_X \operatorname{ch}_j(E)\operatorname{td}_{d-j}(T_X),
\quad d=\dim_\mathbb C X.
\tag{32.7}
$$
其中虚丛的 Euler 特征按加法延拓。

**证明。** Newton 公式只涉及全纯外幂、张量与整数线性组合，故定义全纯虚丛。在底层拓扑 K 群中恰为上述运算，因此 Chern 特征按 (32.5) 缩放。HRR 对实际全纯丛成立，两边均关于虚丛差加法，故适用于该虚丛。积分仅保留普通次数 $2d$ 的项，即得 (32.7)。证毕。

例如取 $X=\mathbb{CP}^2$、$E=T_X$，其 $c_1=3h,c_2=3h^2$，所以 $\operatorname{ch}_0=2,\operatorname{ch}_1=3h,\operatorname{ch}_2=3h^2/2$；Todd 类为 $1+(3/2)h+h^2$。因此
$$
\chi(\mathbb{CP}^2,\psi^m T_X)
=2+\frac92 m+\frac32 m^2.
$$
对正整数 $m$，最后两项的和为 $3m(m+3)/2$，确为整数。当 $m=1$ 得八，当 $m=2$ 得十七。这里 Euler 特征依赖虚丛，不能把 $\psi^m T_X$ 直接当成秩二的实际全纯丛来推导截面维数。

## 习题

<div data-mb-exercise="ch32-ex01" data-mb-answer="ch32-ex01-answer">

**习题 32.1。** 若 $E=L_1\oplus L_2$，直接使用 $\psi^2=E^{\otimes2}-2\Lambda^2E$，核对其等于 $L_1^{\otimes2}+L_2^{\otimes2}$ 的虚丛类。

</div>

<div data-mb-exercise="ch32-ex02" data-mb-answer="ch32-ex02-answer">

**习题 32.2。** 设秩二丛 $E$ 的 $c_1=0,c_2=z$，计算 $\psi^3(E)$ 的虚秩、$c_2$ 与 $\operatorname{ch}_2$。

</div>

<div data-mb-exercise="ch32-ex03" data-mb-answer="ch32-ex03-answer">

**习题 32.3。** 设虚丛最高可能非零 Chern 特征次数为二，且 $\operatorname{ch}(u)$、$\operatorname{ch}(\psi^2u)$、$\operatorname{ch}(\psi^3u)$ 分别记 $A,B,C$，以它们的组合表示三次齐次分量。

</div>

<div data-mb-exercise="ch32-ex04" data-mb-answer="ch32-ex04-answer">

**习题 32.4。** 对曲线 $C$、亏格 $g$ 的秩 $r$ 全纯丛 $E$，设 $\deg c_1(E)=d$。用 (32.7) 计算 $\chi(C,\psi^mE)$。

</div>

<div data-mb-exercise="ch32-ex05" data-mb-answer="ch32-ex05-answer">

**习题 32.5。** 在 $\mathbb{CP}^2$ 切丛的指数多项式例子中，计算 $m=3$ 的值，并用 Newton 运算的虚秩说明为何它不是普通张量立方的秩。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
