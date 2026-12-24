# 第九十八章　幂零模的自同构群与质量恒等式：Fitting 分解怎样数出全部幂零矩阵

经典 Hall 代数中的基元表示一种幂零模类型。如果按同构类计数，一个自然权数是自同构群大小的倒数，它恰好将同构类数量与实际矩阵数量联系起来。本章先算出每个幂零模的自同构群大小，然后不依赖 Jordan 型逐类求和，利用任意线性算子的 Fitting 分解直接数出给定维数的全部幂零矩阵。这一质量恒等式将在下一章进入双旗标配对，导出 Hall–Littlewood 对称函数的正交性。

## 98.1 端同态的维数与块长度

沿用前两章记号，$M_\lambda=\bigoplus_j\mathbb F_q[T]/(T^{\lambda_j})$，共轭分拆 $\lambda'_i$，大小恰为 $i$ 的 Jordan 块数 $m_i=\lambda'_i-\lambda'_{i+1}$。

对两个循环块 $C_a=\mathbb F_q[T]/(T^a)$ 与 $C_b=\mathbb F_q[T]/(T^b)$，任一 $A$-模同态 $f:C_a\to C_b$ 由 $f(1)$ 唯一确定，并且 $T^a f(1)=0$。在 $C_b$ 中这给出维数为 $\min(a,b)$ 的子空间，因为当 $a<b$ 时 $f(1)$ 必属于 $T^{b-a}C_b$，当 $a\ge b$ 时没有额外限制。因此
$$
 \dim_{\mathbb F_q}\operatorname{Hom}_A(C_a,C_b)=\min(a,b).
$$
取块矩阵并使用 $\min(a,b)=\sum_{i\ge1}{\bf1}_{i\le a}{\bf1}_{i\le b}$，得到
$$
 N_\lambda=\dim_{\mathbb F_q}\operatorname{End}_A(M_\lambda)
   =\sum_{a,b\in\lambda}\min(a,b)
   =\sum_i(\lambda'_i)^2 .
 \tag{98.1}
$$
中间求和按 $\lambda$ 的块逐个计数，包含相同大小的不同块的重数。

## 98.2 从顶层判断一个端同态能否逆

考虑顶层商空间 $M_\lambda/TM_\lambda$，每个循环块贡献一个由 $1$ 的像生成的方向。任意模端同态保持 $TM_\lambda$，因而在顶层诱导线性映射。按上一节的描述，从源块 $C_a$ 送入目标块 $C_b$，只有当 $a\ge b$ 时，其顶层坐标才可能非零。因此若按块长度不减的次序排列顶层方向，矩阵为块上三角，第 $i$ 个同长块对角矩阵尺寸为 $m_i$。

**引理。** 模端同态 $f$ 可逆当且仅当所有这些同长块顶层对角矩阵可逆。

一个可逆模同态显然在顶层可逆。反之，若顶层可逆，得 $M_\lambda=f(M_\lambda)+TM_\lambda$，故余核 $C=M_\lambda/f(M_\lambda)$ 满足 $C=TC$。因为 $T$ 在整个 $M_\lambda$ 幂零，它在 $C$ 也幂零，迭代得 $C=T^rC=0$ 对充分大 $r$。所以 $f$ 满射，有限维性使其为双射；逆映射与 $T$ 交换，因此仍为模同态。这就证明了引理（相当于幂零理想情形的 Nakayama 引理）。

从 $\operatorname{End}_A(M_\lambda)$ 到所有顶层同长对角矩阵的线性映射
$$
 \operatorname{End}_A(M_\lambda)\longrightarrow
 \bigoplus_{i\ge1}\operatorname{Mat}_{m_i}(\mathbb F_q)
$$
是满射，因为可选同长块之间的常数倍恒等模映射实现任意这些矩阵，而其他块取零。故每个指定的矩阵元组都有同样数目 $q^{N_\lambda-\sum_i m_i^2}$ 的原像。注意并不需要控制跨块的顶层非对角项，它们不影响块上三角矩阵的可逆性。

## 98.3 自同构群大小

记 $a_\lambda(q)=|\operatorname{Aut}_A(M_\lambda)|$。根据引理和均匀纤维计数，
$$
 a_\lambda(q)=q^{N_\lambda-\sum_i m_i^2}
              \prod_i|\operatorname{GL}_{m_i}(\mathbb F_q)|.
$$
从有序基计数得 $|\operatorname{GL}_m(\mathbb F_q)|=\prod_{j=0}^{m-1}(q^m-q^j)=q^{m^2}\prod_{j=1}^m(1-q^{-j})$。令 $t=q^{-1}$，合并得到
$$
 \boxed{a_\lambda(q)=q^{\sum_i(\lambda'_i)^2}
                       \prod_i\prod_{j=1}^{m_i}(1-t^j).}
 \tag{98.2}
$$
空分拆的自同构群为平凡群，空积仍为一。令
$$
 b_\lambda^{\mathrm{HL}}(t)=\prod_i\prod_{j=1}^{m_i}(1-t^j),
$$
这里是按块重数定义的 Hall–Littlewood 因子，和第三十六章幂和内积中出现的 $\prod_j(1-t^{\lambda_j})$ 是不同的表达。由 (97.4) 及 $\sum_i\lambda'_i=|\lambda|$，
$$
 \sum_i(\lambda'_i)^2=|\lambda|+2n(\lambda),
 \qquad a_\lambda(q)=q^{|\lambda|+2n(\lambda)}b_\lambda^{\mathrm{HL}}(t).
 \tag{98.3}
$$
这是上一章归一化 $q^{n(\lambda)}$ 在配对中出现的原因。

例：$\lambda=(n)$ 时只有一个循环块，$a_{(n)}=q^n(1-t)=q^{n-1}(q-1)$，即截断多项式环中常数项非零的全部单位。$\lambda=(1^n)$ 时 $T=0$，自同构群是整个 $\operatorname{GL}_n$，(98.2) 也给出同一结果。

## 98.4 Fitting 分解和全部幂零矩阵数

记 $N_n(q)$ 为 $\operatorname{Mat}_n(\mathbb F_q)$ 中幂零矩阵的数目（$N_0=1$）。我们将任意线性算子 $L$ 分解为幂零部分与可逆部分。取足够大的 $r$（例如 $r=n$），使 $\operatorname{im}L^r$ 和 $\ker L^r$ 的维数均稳定。令
$$
 V_0=\ker L^r,\qquad V_1=\operatorname{im}L^r.
$$
在 $V_1$ 上，$L$ 满射到自身因而可逆，所以 $V_0\cap V_1=0$；秩零化度公式给二者维数和为 $n$，于是 $V=V_0\oplus V_1$。$L|_{V_0}$ 幂零，$L|_{V_1}$ 可逆。此为 Fitting 分解，且唯一：任何 $L$-不变分解为一幂零支和一可逆支，在充分大幂下核、像必分别为这两支。

给定 $\dim V_0=r$、$\dim V_1=n-r$，有序直和分解 $(V_0,V_1)$ 的数目为
$$
 \frac{|\operatorname{GL}_n|}{|\operatorname{GL}_r||\operatorname{GL}_{n-r}|},
$$
因为 $\operatorname{GL}_n$ 对这些有序分解传递，固定分解的稳定子是两个一般线性群的块对角直积。每个分解上，幂零限制有 $N_r(q)$ 种、可逆限制有 $|\operatorname{GL}_{n-r}|$ 种。由 Fitting 唯一性，每个 $L$ 恰被计一次。因此
$$
 \frac{q^{n^2}}{|\operatorname{GL}_n|}
 =\sum_{r=0}^n\frac{N_r(q)}{|\operatorname{GL}_r|}.
 \tag{98.4}
$$
令 $(t;t)_n=\prod_{i=1}^n(1-t^i)$、$(t;t)_0=1$，左端为 $1/(t;t)_n$。将 $n$ 与 $n-1$ 两等式相减，
$$
 \frac{N_n(q)}{|\operatorname{GL}_n|}
 =\frac1{(t;t)_n}-\frac1{(t;t)_{n-1}}
 =\frac{t^n}{(t;t)_n}.
 \tag{98.5}
$$
对 $n=0$ 也按定义成立。因此
$$
 \boxed{N_n(q)=q^{n^2-n}.}
 \tag{98.6}
$$
特别地均匀随机取一个 $n$ 阶矩阵，它为幂零的概率恰为 $q^{-n}$。这个计数不需要先枚举所有 Jordan 型，完全来自 Fitting 分解。

## 98.5 质量恒等式及其生成函数

在幂零矩阵集合中，$\operatorname{GL}_n$ 按共轭作用，每个 Jordan 型 $\lambda$ 对应一个轨道，稳定子就是模自同构群，故轨道大小为 $|\operatorname{GL}_n|/a_\lambda(q)$。将所有轨道大小相加并除以 $|\operatorname{GL}_n|$，从 (98.5) 得到质量恒等式
$$
 \boxed{\sum_{\lambda\vdash n}\frac1{a_\lambda(q)}
       =\frac{t^n}{(t;t)_n}.}
 \tag{98.7}
$$
若定义 $B(z)=\sum_{n\ge0} t^n z^n/(t;t)_n$，对系数逐项比较可验证
$$
 (1-tz)B(z)=B(tz).
$$
常数项为一，递推唯一确定系数，反复迭代并使用 $0<t<1$（$q$ 是有限域大小），便得
$$
 B(z)=\prod_{j\ge1}(1-t^jz)^{-1}.
 \tag{98.8}
$$
这一无限乘积的每个固定次数系数绝对收敛：所有系数非负，固定次数的求和可由 $\sum_{j\ge1}t^j$ 的同次幂上界。因此也可把 (98.8) 理解为有系数意义的幂级数恒等式。相应地，
$$
 \sum_{\lambda}\frac{q^{|\lambda|}z^{|\lambda|}}{a_\lambda(q)}
 =\sum_{n\ge0}\frac{z^n}{(t;t)_n}
 =\prod_{j\ge0}(1-t^jz)^{-1}.
 \tag{98.9}
$$
这正是下一章处理双旗标相交矩阵的基本单元：每个交格将贡献一份幂零矩阵质量，而不是简单的单项式权数。

## 习题

<div data-mb-exercise="ch98-ex01">

取 $\lambda=(3,2,2,1)$，求 $\operatorname{End}_A(M_\lambda)$ 的维数和 $a_\lambda(q)$ 的表达，分别核对通过共轭分拆计算及同长对角块计数所得到的幂次。

</div>

<div data-mb-exercise="ch98-ex02">

对于 $M=C_1\oplus C_2$，用块同态参数直接证明其自同构群大小为 $q^3(q-1)^2$，并核对 (98.2)。

</div>

<div data-mb-exercise="ch98-ex03">

在二维情形，直接计算两个 Jordan 型 $(2)$、$(1,1)$ 的轨道大小，并核对总幂零矩阵个数 $q^2$。

</div>

<div data-mb-exercise="ch98-ex04">

利用 Fitting 分解，求 $n$ 阶随机均匀矩阵的幂零部分维数恰为 $r$ 的概率。说明 $r=0,n$ 时分别得到什么。

</div>

<div data-mb-exercise="ch98-ex05">

用 (98.9) 比较 $z^3$ 的系数，并将它与 $\lambda=(3),(2,1),(1,1,1)$ 的三个归一化质量直接相加所得结果核对。

</div>
