# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 因为偶数坐标的方差为零，对每个 $m\ge1$，
$$
X_{2m}=\sum_{k=1}^m\frac{g_{2k-1}}{\sqrt{k(k+1)}}e_{2k-1}.
$$
利用 $1/[k(k+1)]=1/k-1/(k+1)$，从 $k=1$ 开始的全和为 $1$，从 $k=m+1$ 开始的尾和为 $1/(m+1)$。总方差有限，可以应用定理 1.2 的式（1.3），得到
$$
\mathbb E\|X\|^2=1,\qquad
\mathbb E\|X-X_{2m}\|^2=\frac{1}{m+1}.
$$
对非负随机变量 $\|X-X_{2m}\|^2$ 用马尔可夫不等式，得到
$$
\mathbb P(\|X-X_{2m}\|>\varepsilon)
\le \min\left\{1,\frac{1}{(m+1)\varepsilon^2}\right\}.
$$
对固定的 $\varepsilon>0$，此上界趋于零。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 记 $Z_N=\langle X_N,h\rangle$、$Z=\langle X,h\rangle$，以及
$$
v_N=\sum_{n=1}^N a_nh_n^2,\qquad
v=\sum_{n=1}^{\infty}a_nh_n^2.
$$
由于 $h_n^2\le\|h\|^2$ 且总方差有限，$v_N$ 递增到有限值 $v$。有限和 $Z_N$ 服从 $\mathcal N(0,v_N)$。为看清这一点，令 $c=(\sqrt{a_n}h_n)_{1\le n\le N}$。独立标准高斯向量 $(g_1,\ldots,g_N)$ 的联合密度只依赖于欧氏范数，因此在正交变换下不变：变换保持范数，且雅可比行列式的绝对值为 $1$。若 $c\ne0$，取第一行为 $c/\|c\|$ 的正交矩阵，则 $Z_N$ 与 $\|c\|g_1$ 同分布，而 $\|c\|^2=v_N$。若 $c=0$，则 $Z_N=0$。

由柯西–施瓦茨不等式和定理 1.2 的式（1.3），
$$
\mathbb E|Z_N-Z|^2\le \|h\|^2\sum_{n>N}a_n\longrightarrow0.
$$
若 $v=0$，则所有 $Z_N$ 都为零，上式给出 $Z=0$ 几乎处处。若 $v>0$，则充分大的 $N$ 有 $v_N>0$。记 $\Phi$ 为标准正态的分布函数。对任意 $t\in\mathbb R$ 和 $\delta>0$，令 $p_N=\mathbb P(|Z_N-Z|>\delta)$。马尔可夫不等式给出 $p_N\to0$。在 $|Z_N-Z|\le\delta$ 上，$Z_N\le t-\delta$ 蕴含 $Z\le t$，而 $Z\le t$ 蕴含 $Z_N\le t+\delta$，故
$$
\Phi\left(\frac{t-\delta}{\sqrt{v_N}}\right)-p_N
\le\mathbb P(Z\le t)
\le\Phi\left(\frac{t+\delta}{\sqrt{v_N}}\right)+p_N.
$$
先令 $N\to\infty$，再令 $\delta\downarrow0$。由 $\Phi$ 的连续性，$\mathbb P(Z\le t)=\Phi(t/\sqrt v)$。这给出了所求的分布。

特别地，$\mathbb E\langle X,h\rangle^2=v$。对 $h+k$、$h$、$k$ 分别用这个二阶矩公式，再展开平方，得到
$$
\mathbb E[\langle X,h\rangle\langle X,k\rangle]
=\sum_{n=1}^{\infty}a_nh_nk_n.
$$
这里乘积可积是因为两个因子都有有限二阶矩；右侧绝对收敛是因为 $|h_nk_n|\le\|h\|\|k\|$ 且 $\sum_n a_n<\infty$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 设 $S_N=\sum_{n=1}^{N}Y_n^2$，则 $S_N$ 非负且递增。与定理 1.2 的证明一样，单调收敛给出
$$
\mathbb E S=\sum_{n=1}^{\infty}\mathbb E Y_n^2<\infty,
\qquad S=\lim_{N\to\infty}S_N.
$$
故 $A=\{S<\infty\}$ 的概率为 $1$。在 $A$ 上取 $Y=(Y_n)_{n\ge1}$，在 $A^c$ 上取 $Y=0$。每个 $\pi_N(Y)$ 都是可测的有限维向量，因为其各坐标是 $\mathbf{1}_A Y_n$。所以 $Y$ 对柱集的原像可测；由命题 1.5，$Y$ 对所有 Borel 集的原像可测。最后，$\|Y\|^2=S$ 几乎处处成立，所以 $\mathbb E\|Y\|^2=\sum_n\mathbb E Y_n^2$。

反例取样本空间 $\mathbb N$，所有子集可测，且 $\mathbb P(\{m\})=2^{-m}$。令 $Y_n(m)=2^{n/2}\mathbf{1}_{\{m=n\}}$。对每个样本 $m$，只有第 $m$ 个坐标非零，因此该序列属于 $\ell^2$，长度平方为有限数 $2^m$。然而每个 $\mathbb E Y_n^2=2^n2^{-n}=1$，所以二阶矩之和无穷。这个例子也说明，长度平方几乎处处有限，并不保证其期望有限。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 取定理 1.2 中的 $a_n=2^{-n}$，得到坐标独立的向量 $X$。所用的总方差为 $\sum_{n=1}^{\infty}2^{-n}=1$，所以 $\mathbb E\|X\|^2=1$。再取一个标准高斯实随机变量 $g$，令 $u=(2^{-n/2})_{n\ge1}$、$Y=gu$。由于 $\|u\|^2=1$，映射 $t\mapsto tu$ 是从 $\mathbb R$ 到 $\ell^2$ 的连续映射，所以 $Y$ 是 $\ell^2$ 值随机向量。它的第 $n$ 个坐标为 $2^{-n/2}g$，服从 $\mathcal N(0,2^{-n})$，且 $\mathbb E\|Y\|^2=\mathbb E g^2=1$。

取柱集 $C=\{x\in\ell^2:x_2=2^{-1/2}x_1\}$。$Y$ 的坐标满足该等式，故 $\mathbb P(Y\in C)=1$。对 $X$，该等式几乎处处等价于 $g_2=g_1$。由练习 1.2 题解中的有限高斯和计算，$g_2-g_1$ 服从 $\mathcal N(0,2)$，有连续密度，所以 $\mathbb P(X\in C)=0$。因此两个分布虽有相同的单坐标边缘分布，却有不同的前两个坐标的联合分布。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 令 $p=\mathbb P(|g_1|\ge1)$。标准高斯密度处处为正，所以 $0<p<1$。对每个 $j\ge1$，选正整数 $L_j$ 使 $(1-p)^{L_j}\le2^{-j-1}$。把坐标依次分成互不相交的有限块 $I_1,I_2,\ldots$，其中第 $j$ 块有 $L_j$ 个坐标。令
$$
B_j=\{x\in\ell^2:\max_{n\in I_j}|x_n|\ge1\},
\qquad C_m=\bigcap_{j=1}^{m}B_j.
$$
每个 $B_j$ 和 $C_m$ 都只依赖有限个坐标，所以是柱集。按定义 1.4 在包含第 $j$ 块的首段上计算，由式（1.1）的独立性有 $q(B_j^c)=(1-p)^{L_j}$。对前 $m$ 块使用有限次并集的概率上界，得到
$$
q(C_m)\ge1-\sum_{j=1}^m q(B_j^c)
\ge1-\sum_{j=1}^m 2^{-j-1}\ge\frac12 .
$$
若 $x$ 属于所有 $C_m$，它在每个块内至少有一个平方不小于 $1$ 的坐标。因各块互不相交，它的坐标平方和至少为 $m$，对所有 $m$ 都如此。这与 $x\in\ell^2$ 矛盾，所以交集为空。

最后，$D_m=C_m\setminus C_{m+1}$ 是两两不交的柱集，且对每个 $m$ 有 $C_m=\bigcup_{j\ge m}D_j$。若 $q$ 在柱集代数上可数可加，便有 $q(C_1)=\sum_{j\ge1}q(D_j)\le1$，进而 $q(C_m)=\sum_{j\ge m}q(D_j)\to0$。这与 $q(C_m)\ge1/2$ 矛盾。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 记 $v=(2,-1)$。$Y$ 中心化且 $\|Y\|^2=5$，所以定义 2.1 适用。由 $\mathbb E\varepsilon^2=1$，对任意 $h,k\in\mathbb R^2$ 有
$$
\langle C_Yh,k\rangle=\langle v,h\rangle\langle v,k\rangle.
$$
因此 $C_Yh=\langle v,h\rangle v$，标准基下的矩阵为
$$
\begin{pmatrix}4&-2\\-2&1\end{pmatrix}.
$$
像为零当且仅当 $2h_1-h_2=0$，故 $\ker C_Y=\operatorname{span}\{(1,2)\}$。按定义 2.3，迹为 $4+1=5$。

因为 $v=\sqrt5 f_1$ 且 $v\perp f_2$，所以 $C_Yf_1=5f_1$，$C_Yf_2=0$。新基下的对角项为 $5,0$，对角和仍为 $5$，也等于命题 2.2 中的 $\mathbb E\|Y\|^2$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由 $U$ 的分布，
$$
\mathbb EU=\mathbb EU^3=0,\qquad
\mathbb EU^2=\mathbb EU^4=2/3.
$$
于是 $\mathbb EV=0$，$\mathbb EV^2=2/3-(2/3)^2=2/9$，并且
$$
\mathbb E(UV)=\mathbb EU^3-\tfrac23\mathbb EU=0.
$$
对 $V'$，均值与方差不变，而 $\mathbb E(UV')=0$ 由独立性得到。因此按定义 2.1，两个向量的协方差矩阵都是
$$
\begin{pmatrix}2/3&0\\0&2/9\end{pmatrix}.
$$

第一个向量的支集是 $\{(-1,1/3),(0,-2/3),(1,1/3)\}$：每个列出的点都有正概率，集合外的点有一个避开这三个点的小球。第二个向量的坐标独立，由命题 2.7，其支集是
$$
\{-1,0,1\}\times\{-2/3,1/3\}.
$$
例如 $(0,1/3)$ 属于第二个支集，但在第一个向量中，$U=0$ 必定给出 $V=-2/3$，所以这个点不属于第一个支集。对角协方差不能代替支集计算中的独立性。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 由例题 2.8 的公式，$y=Ch$ 必须满足 $y\in M$，且 $y_{2n}=4^{-n}h_{2n}$。因而
$$
\sum_{n\ge1}16^n|y_{2n}|^2=\sum_{n\ge1}|h_{2n}|^2<\infty.
$$
反过来，若 $y\in M$ 且左侧有限，取 $h_{2n}=4^ny_{2n}$、$h_{2n-1}=0$，则 $h\in H$ 且 $Ch=y$。这给出了值域的充要条件。

$M$ 中只含有限个非零坐标的向量全都满足这个条件。对任意 $y\in M$，其有限截断按范数趋于 $y$，所以值域的闭包包含 $M$；又因值域包含于闭集 $M$，闭包恰为 $M$。具体地，取
$$
y_*=\sum_{n\ge1}4^{-n}e_{2n}.
$$
它的平方和为 $\sum_{n\ge1}16^{-n}<\infty$，故 $y_*\in M$；但 $\sum_{n\ge1}16^n|(y_*)_{2n}|^2=\sum_{n\ge1}1=\infty$，故 $y_*\notin C(H)$。它属于概率律的支集，却不是协方差算子的一个值。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** $Z_m$ 的前 $m$ 个坐标独立、中心化，各有方差 $1/m$，其余坐标恒为零。记 $P_m$ 为前 $m$ 条轴上的正交投影，由命题 2.4，
$$
C_{Z_m}=\frac1m P_m,\qquad \operatorname{tr}C_{Z_m}=1.
$$
投影不增大范数且 $P_me_1=e_1$，所以 $\|C_{Z_m}\|_{\mathrm{op}}=1/m$。对每个单位向量 $h$，由定义 2.1，
$$
\mathbb E|\langle Z_m,h\rangle|^2
=\frac1m\|P_mh\|^2\le \frac1m.
$$
上界对所有单位方向相同，且在 $h=e_1$ 时取到。

另一方面，正交性和 $\varepsilon_n^2=1$ 给出 $\|Z_m\|^2=m^{-1}\sum_{n=1}^m\varepsilon_n^2=1$ 几乎必然。因此 $\mathbb E\|Z_m\|^2$ 不趋于零，且 $\mathbb P(\|Z_m\|>1/2)=1$。$Z_m$ 既不在均方意义下，也不在概率意义下趋于零。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 因为 $X-P_uX$ 与 $P_uX$ 正交，勾股等式、定义 2.1 和命题 2.4 给出
$$
\begin{aligned}
\mathbb E\|X-P_uX\|^2
&=\mathbb E\|X\|^2-\mathbb E|\langle X,u\rangle|^2\\
&=\sum_n v_n-\sum_n v_n|\langle u,e_n\rangle|^2.
\end{aligned}
$$
由 Parseval 等式，最后一项中的权重 $|\langle u,e_n\rangle|^2$ 非负且和为一。若所有 $v_n=0$，误差恒为零，每个单位向量都达到最小值。

否则，设 $b=\sup_n v_n>0$。由于 $\sum_n v_n<\infty$，集合 $J=\{n:v_n\ge b/2\}$ 有限；由上确界的定义，它非空。$J$ 之外的值都小于 $b/2$，所以 $J$ 中的最大值就是全列的最大值 $b$。加权和 $\sum_n v_n|\langle u,e_n\rangle|^2$ 至多为 $b$，沿任意一条方差为 $b$ 的坐标轴取 $u$ 就达到它。故最小误差为 $\sum_n v_n-b$。

要达到这个误差，必须且只须
$$
\sum_n(b-v_n)|\langle u,e_n\rangle|^2=0.
$$
各项非负，所以这等价于 $u$ 在每条方差小于 $b$ 的轴上的系数为零。也就是说，全部最优方向恰好是由方差为 $b$ 的那些基向量张成的空间中的单位向量。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 对 $t=(t_1,t_2)$，联合特征函数是投影 $\langle X,t\rangle$ 在参数 $1$ 的特征函数，由式（3.1）为
$$
\mathbb E e^{it\cdot X}
=\exp\!\left(i(t_1-t_2)-t_1^2-t_1t_2-t_2^2\right).
$$
$X_1,X_2$ 的协方差是 $1$，而独立的均方有限变量协方差为零，故它们不独立。

直接计算 $Cf_+=3f_+$，$Cf_-=f_-$；均值在两轴上的投影分别为 $0,\sqrt2$。因此 $U=\langle X,f_+\rangle\sim\mathcal N(0,3)$，$V=\langle X,f_-\rangle\sim\mathcal N(\sqrt2,1)$。将任意 $af_++bf_-$ 代入式（3.1），得 $U,V$ 的联合特征函数为 $\exp(-3a^2/2)\exp(i\sqrt2 b-b^2/2)$。它等于边缘律乘积的特征函数，所以由引理 3.2，$U,V$ 独立。式（3.3）给出 $\mathbb E\|X\|^2=2+4=6$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $u\in\ell^2$，因为 $\sum_n 4^{-n}=1/3$。正的对角算子 $D$ 有界，由 Cauchy–Schwarz，秩一算子 $x\mapsto\langle x,u\rangle u$ 也有界。两者都自伴且非负，所以 $C$ 有这些性质。其标准基对角项为 $4^{-n}+u_n^2=2\cdot4^{-n}$，据定义 3.4，
$$
\operatorname{tr}C=2\sum_{n\ge1}4^{-n}=2/3 .
$$
若 $x\ne0$，至少一个 $x_n\ne0$，于是 $\langle Cx,x\rangle=\sum_n4^{-n}x_n^2+\langle x,u\rangle^2>0$，故 $\ker C=\{0\}$，定理 3.6 给出支集为整个 $\ell^2$。

取独立标准正态 $G_0,G_1,G_2,\ldots$，令
$$
X=G_0u+\sum_{n\ge1}2^{-n}G_ne_n .
$$
由定理 1.2，第二项按范数几乎处处和在均方中收敛。每个投影的有限截断都是独立中心正态的有限线性组合；对其特征函数用有界收敛，所得投影是中心正态。独立性与均方收敛给出两项之间的投影交叉协方差为零，而两项各自的协方差分别是 $x\mapsto\langle x,u\rangle u$ 和 $D$。所以 $X$ 的律为 $\mathcal N_H(0,C)$。第一、二坐标的协方差仅来自公共项 $G_0u$，为 $u_1u_2=1/8$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 对任意 $z\in K$，用有界伴随 $T^*:K\to H$ 写
$$
\langle TX+b,z\rangle=\langle X,T^*z\rangle+\langle b,z\rangle .
$$
这是正态变量（可能为常量），其均值为 $\langle Tm+b,z\rangle$。中心化后，对两个测试向量 $z,w\in K$，投影乘积期望为 $\langle CT^*z,T^*w\rangle=\langle TCT^*z,w\rangle$，所以协方差为 $TCT^*$；其正迹类性也由定理 3.6 的必要性保证。

令 $M=(\ker C)^\perp$。$X$ 几乎必然落在 $m+M$，故 $TX+b$ 的支集包含在闭仿射空间 $F=Tm+b+\overline{T(M)}$。反过来，对任意 $y\in F$ 和 $r>0$，存在 $x\in m+M$ 使 $Tx+b\in B(y,r)$。此开球在仿射映射下的原像是开集且包含支集中的点 $x$，所以它有正的 $X$ 概率。由支集定义，$y$ 在 $TX+b$ 的支集中。因此支集恰为 $F$。

例如，在 $H=K=\ell^2$ 取 $Ce_n=4^{-n}e_n$，$m=b=0$，而 $Te_n=2^{-n}e_n$。此时 $M=\ell^2$，$T(M)$ 包含所有仅有限多个非零坐标的向量，但 $(2^{-n})_{n\ge1}$ 不在它里面：其原像的所有坐标必须等于 $1$。故 $T(M)$ 稠密但不闭，不能省去闭包。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由式（3.2）及 Parseval 等式，$\|X-m\|^2$ 的律是 $\sum_j\lambda_jG_j^2$ 的律。记 $Z_N=\sum_{j\le N}\lambda_jG_j^2$，有 $\mathbb EZ_N=\sum_{j\le N}\lambda_j$。单项四阶矩为 $\mathbb EG_j^4=3$，而不同 $j$ 的乘积期望由独立性为 $\mathbb E(G_j^2G_k^2)=1$。因此
$$
\mathbb EZ_N^2
=\left(\sum_{j\le N}\lambda_j\right)^2+2\sum_{j\le N}\lambda_j^2 .
$$
由于 $\sum_j\lambda_j<\infty$，$\sum_j\lambda_j^2\le(\sum_j\lambda_j)^2<\infty$。非负的 $Z_N$ 和 $Z_N^2$ 都递增，所以用单调收敛取极限，再减去均值平方，得到 $\operatorname{Var}(\|X-m\|^2)=2\sum_j\lambda_j^2$。Chebyshev 不等式给出
$$
\mathbb P\!\left(\left|\|X-m\|^2-\operatorname{tr}C\right|>r\right)
\le \frac{2\sum_j\lambda_j^2}{r^2}.
$$
若 $C=0$，向量恒等于 $m$，等式和上界的两端分别都是零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 核 $k(s,t)=\min(s,t)-st$ 是有界对称实函数。对每个 $f\in L^2(0,1)$，按 Cauchy–Schwarz，$Cf$ 的逐点积分有定义，且 $|Cf(s)|\le\|k\|_\infty\|f\|_{L^2}$。因此它定义了有界线性算子。两个 $L^2$ 函数在此有限区间都属于 $L^1$，所以用 Fubini 和 $k(s,t)=k(t,s)$ 得自伴性。

对连续的 $f$，令 $u=Cf$，则
$$
u(s)=(1-s)\int_0^s t f(t)\,dt+s\int_s^1(1-t)f(t)\,dt .
$$
求导后两项的区间端点贡献抵消，余下 $u'(s)=-\int_0^s t f(t)\,dt+\int_s^1(1-t)f(t)\,dt$。故 $u''(s)=-f(s)$，且 $u(0)=u(1)=0$。连续的 $e_n(s)=\sqrt2\sin(n\pi s)$ 满足 $e_n''=-(n\pi)^2 e_n$，所以 $Ce_n-e_n/(n\pi)^2$ 的二阶导数为零且两端为零，必须恒为零。

正弦基是 $L^2(0,1)$ 的正交归一基（也可由将函数奇延拓到 $[-1,1]$ 后应用 Fourier 基完备性得到，见《Fourier 分析与调和分析》第三章）。按这组基展开，由 $C$ 的有界性取极限，得 $\langle Cf,f\rangle=\sum_{n\ge1}|\langle f,e_n\rangle|^2/(n\pi)^2\ge0$。对常函数 $1$ 用同一基的 Parseval 等式，
$$
1=\sum_{n\ge1}\frac{2(1-(-1)^n)^2}{(n\pi)^2}
=\frac8{\pi^2}\sum_{n\ {\rm odd}}\frac1{n^2}.
$$
奇数项的和是全和的 $3/4$，因为偶数项是全和的 $1/4$；所以 $\sum_{n\ge1}(n\pi)^{-2}=1/6$。因此 $C$ 正迹类，定理 3.6 给出 $X=\sum_{n\ge1}(n\pi)^{-1}G_ne_n$ 的律为 $\mathcal N_H(0,C)$，$\mathbb E\|X\|_{L^2}^2=1/6$。这只构造了 $L^2$ 随机向量，没有为每个样本指定逐点版本。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 核是第三条标准坐标轴，故 $M=\{(a,b,0):a,b\in\mathbb R\}$。$C^{1/2}=\operatorname{diag}(2,1,0)$，故 $\mathcal H_C=M$ 并且 $\|(a,b,0)\|_C^2=a^2/4+b^2$。对 $h=(2,-1,0)$，有 $\|h\|_C^2=2$，而式（4.2）的全部正坐标给出 $\ell_h(x)=x_1/2-x_2$。因此式（4.3）的密度就是 $\exp(x_1/2-x_2-1)$，在 $\mu$ 全概率平面 $x_3=0$ 上成立。

$k$ 的第三坐标非零。平移律的支集是 $x_3=10^{-6}$，原律全落在 $x_3=0$，两律互相奇异。不存在用“第三坐标方差很小”来近似这一步的必要：这里它正好为零。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 定义 4.1 与命题 4.2 给出
$$
\mathcal H_C=M\cap \bigcup_{m\ge1}\bigcap_{N\ge1}
\left\{x\in H:\sum_{j\le N}\frac{x_j^2}{\lambda_j}\le m\right\}.
$$
有限加权平方和是连续函数，括号内的集合闭；$M$ 也闭，所以 $\mathcal H_C$ 是 Borel 集。当正特征值有无穷多个，由式（3.2），在 $\mu$ 下 $x_j/\sqrt{\lambda_j}$ 相互独立且服从标准正态。将定理 1.6 应用于 $a_j=1$，得到加权平方和是 $\sum_jG_j^2=+\infty$ 几乎处处，因此 $\mu(\mathcal H_C)=0$。若正特征值只有有限个，则 $\mathcal H_C=M$，而 $\mu(M)=1$。

这里的稠密性只说明任意开球在 $M$ 中的非空相对部分都含某个 $\mathcal H_C$ 中的点，不说明整个 $\mathcal H_C$ 会获得正概率。不矛盾；例如一条具有连续密度的实轴上的有理数也稠密且概率为零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 这里 $M=\ell^2$，且 $\sum_j h_j^2/\lambda_j=\sum_j1/j^2<\infty$，故 $h\in\mathcal H_C$。固定 $j$，当 $N\ge j$ 时，式（4.2）和坐标独立性给出 $\int\ell_{h,N}(x)x_j\,d\mu(x)=h_j$。因为 $x_j\in L^2(\mu)$ 且 $\ell_{h,N}\to\ell_h$ 于 $L^2(\mu)$，Cauchy–Schwarz 允许取极限，于是 $\int\ell_h(x)x_j\,d\mu(x)=h_j$。

若有 $b\in\ell^2$ 满足题中的等式，则由定义 2.1，$\int\langle x,b\rangle x_j\,d\mu(x)=\lambda_j b_j$。二式结合，得到每个 $j$ 都有 $b_j=h_j/\lambda_j=2^j/j$，这些坐标甚至不趋于零，故不可能属于 $\ell^2$。所以公式中的 $\ell_h$ 是一个可测、均方有限的极限，未必是整个 $H$ 上的连续线性泛函。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 写 $L_{h,N}$、$L_{k,N}$ 为式（4.2）对两种位移的有限坐标密度。两者相乘时，线性项变成 $\ell_{h+k,N}$，但常数项是 $-(S_{h,N}+S_{k,N})/2$。由正态指数矩，
$$
\int L_{h,N}L_{k,N}\,d\mu
=\exp\!\left(\tfrac12[S_{h+k,N}-S_{h,N}-S_{k,N}]\right)
=\exp\!\left(\sum_{j\le N}\frac{h_jk_j}{\lambda_j}\right),
$$
其中 $S_{h,N}=\sum_{j\le N}h_j^2/\lambda_j$，其余同理。由 Cauchy–Schwarz，指数中的和绝对收敛到 $\langle h,k\rangle_C$。定理 4.3 的证明给出两个密度各自在 $L^2(\mu)$ 中的收敛，故它们的乘积在 $L^1(\mu)$ 中收敛：可将差拆成 $(L_{h,N}-L_h)L_{k,N}+L_h(L_{k,N}-L_k)$，分别用 Cauchy–Schwarz，且 $L_{k,N}$ 的 $L^2$ 范数有界。这便证明第一式。取 $k=h$ 并用 $\int L_h\,d\mu=1$，展开 $\int(L_h-1)^2\,d\mu$ 即得第二式。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 若 $h=0$，两律相等，公式的右侧为零。若 $h\notin\mathcal H_C$，由定理 4.3 的奇异性，有一个集合的概率差绝对值为 $1$，距离不可能更大，所以等于 $1$。

现在设 $h\in\mathcal H_C$ 且 $S=\|h\|_C^2>0$，写 $L_h=\exp(\ell_h-S/2)$。对任意 Borel 集，概率差等于该集上 $L_h-1$ 的积分。$\int(L_h-1)\,d\mu=0$，故正、负部分的积分大小相同；上确界取在 $A=\{\ell_h>S/2\}$，距离为 $\mu_h(A)-\mu(A)$。

在 $\mu$ 下 $\ell_h$ 为 $\mathcal N(0,S)$。定理 4.3 证明里的几乎处处收敛子列既在 $\mu$ 下成立，也在与之等价的 $\mu_h$ 下成立。对 $\mu$ 几乎每个 $x$，因此可在子列上同时取 $\ell_{h,N}(x)$ 与 $\ell_{h,N}(x+h)$ 的极限；两者之差为 $S_N$，故 $\ell_h(x+h)=\ell_h(x)+S$。这给出 $\ell_h$ 在 $\mu_h$ 下的 $\mathcal N(S,S)$ 分布。所以 $\mu_h(A)=\Phi(\sqrt S/2)$，$\mu(A)=1-\Phi(\sqrt S/2)$。相减得到 $2\Phi(\|h\|_C/2)-1$，其中未多乘一个 $2$，因为题目使用的是概率差的上确界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 在 $L^2([0,1])$ 中取 $g_t(u)=\mathbf1_{[0,t]}(u)-t$，其内积恰为 $\langle g_s,g_t\rangle=\min(s,t)-st$，故式（5.1）的每个和是某个有限向量和的平方范数，非负。取 $s\le t$，$g_t-g_s=\mathbf1_{(s,t]}-(t-s)$ 几乎处处，积分其平方得到 $(t-s)-(t-s)^2$，即 $d_K(s,t)^2=|t-s|-(t-s)^2$。迹由式（5.3）给出 $\int_0^1(t-t^2)\,dt=1/6$。例如这个差界足以由定理 5.2 取得每个 $\eta<1/2$ 的连续版本。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 取标准正态 $Z$，令 $X(t)=Z\sin(\pi t)$。任何有限组读数的线性组合仍是同一个 $Z$ 的常数倍，故中心高斯，它的核就是题给的函数。协方差迹为 $\mathbb E Z^2\int_0^1\sin^2(\pi t)dt=1/2$。而路径积分等于 $(2/\pi)Z$，所以方差为 $4/\pi^2$。总迹衡量所有方向合起来的能量，路径积分只测量函数 $\mathbf1$ 的投影；$\sin(\pi t)$ 与常函数不共线，所以这个投影并没有包含全部能量。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 每个二阶主子矩阵的对角线都为一，非对角项为 $\pm3/4$，因而两个特征值均为 $1\pm3/4>0$。但取 $a=(-1,1,1)^{\mathsf T}$，三个非对角交叉项（每对只算一次）都是 $-3/4$，故
$$
a^{\mathsf T}Ga=3+2(-3/4-3/4-3/4)=-3/2.
$$
若 $G$ 是三条随机读数的协方差，这就会是 $-X_1+X_2+X_3$ 的方差，却小于零，矛盾。逐对合法没有检验这三个变量同时作线性组合时的约束。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 三角脉冲支撑在 $[1/2-1/n,1/2+1/n]$，所以
$$
\mathbb E\|X_n\|_{L^2}^2=2\int_0^{1/n}(1-nu)^2du=\frac{2}{3n}.
$$
另一方面 $X_n(1/2)=Z$ 对每个 $n$ 都有相同的非退化正态律。若在 $C[0,1]$ 中依分布收敛到一条连续随机曲线，则在每个固定有理时点 $t\ne1/2$，由于脉冲最终不再覆盖该点，极限评价必为零。对这样的时点取可数交并用连续性，极限曲线几乎必然处处为零；但 $1/2$ 处的评价也是连续映射，极限评价必须具有 $Z$ 的分布，矛盾。这显示观察一个点与观察 $L^2$ 误差并不是同一种收敛。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 对布朗运动，
$$
(C\mathbf1)(s)=\int_0^s t\,dt+\int_s^1 s\,dt=s-s^2/2,\qquad
\langle C\mathbf1,\mathbf1\rangle=1/3 .
$$
对布朗桥，积分核多减去 $st$，因此 $C\mathbf1$ 再减去 $s/2$，得到 $(s-s^2)/2$，总积分为 $1/12$。这两个二次型分别是 $\int_0^1 W(t)\,dt$ 和 $\int_0^1 (W(t)-tW(1))\,dt$ 的方差。桥把终点的分量减掉，剩下的路径面积方差更小。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $S=1/2+1/4+1/4=1$，$CA^\ast$ 的非零坐标为 $(1/2,1/4)$，所以读数 $2$ 给出条件均值 $(1,1/2,0,\ldots)$。从前两坐标协方差减去列向量 $(1/2,1/4)^{\mathsf T}$ 与自身的外积，得到
$$
\begin{pmatrix}1/4&-1/8\\-1/8&3/16\end{pmatrix}.
$$
其余坐标与读数独立，仍保留原来方差 $2^{-j}$（$j\ge3$），与前两坐标的交叉协方差仍为零。原协方差迹为一，读数减少的迹为 $1/4+1/16=5/16$，故剩余迹 $11/16$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 记 $v=(1,2)^{\mathsf T}$、第一坐标方向为 $e_1$。有 $S=\lambda vv^{\mathsf T}$，在 $\operatorname{span}\{v\}$ 的特征值为 $5\lambda$，正交方向特征值为零，故 $S^\dagger=vv^{\mathsf T}/(25\lambda)$。又 $CA^\ast=\lambda e_1v^{\mathsf T}$，因此 $B=e_1v^{\mathsf T}/5$。有效读数形如 $y=x_1v$，给 $By=x_1e_1$，剩余协方差是 $C-\lambda e_1\otimes e_1$。第一坐标已确定，其他坐标的条件律与原边际一样；这同直接观测 $X_1=x_1$ 并无差别。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 记 $G=\langle X,h\rangle$。$\operatorname{Cov}(G,Y)=v$、$\operatorname{Var}Y=v+\tau^2$，所以给定 $Y=y$ 后
$$
\mathbb E[G\mid Y=y]=\frac{v}{v+\tau^2}\,y,\qquad
\operatorname{Var}(G\mid Y=y)=v-\frac{v^2}{v+\tau^2}
=\frac{v\tau^2}{v+\tau^2}.
$$
若噪声方差趋于零，均值对读数的系数趋于一，剩余方差为零，符合精确观测。若噪声方差趋于无穷，对每个固定 $y$，均值系数趋于零；剩余方差趋于先验方差 $v$。这个传感器几乎没有解释原有的不确定性。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 读数矩阵为 $S=\begin{pmatrix}1/2&1/2\\1/2&1\end{pmatrix}$，逆为 $\begin{pmatrix}4&-2\\-2&2\end{pmatrix}$。时刻 $1/4,3/4$ 的交叉向量分别为 $(1/4,1/4)^{\mathsf T}$ 和 $(1/2,3/4)^{\mathsf T}$，乘逆得到两行系数 $(1/2,0)$、$(1/2,1/2)$，故条件均值是 $(a/2,(a+b)/2)$。式（6.4）给两条边际剩余方差均为 $1/8$，交叉项是 $1/4-(1/2,0)(1/2,3/4)^{\mathsf T}=0$。所以它们在给定读数后的条件律为独立高斯；即使未给定读数时有正的协方差，也不矛盾。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 令 $J=\int_0^1 W_t\,dt$。确定网格的 Riemann 和在均方下趋向 $J$，与 $W_1$ 联合高斯，可对它和读数作有限维回归。由布朗运动核，
$$
\operatorname{Var}J=\int_0^1\int_0^1\min(s,t)\,ds\,dt=\frac13,\quad
\operatorname{Cov}(J,Y)=\int_0^1 t\,dt=\frac12,\quad
\operatorname{Var}Y=1+\tau^2 .
$$
因此给定 $y$ 的均值是 $y/[2(1+\tau^2)]$，方差为 $1/3-1/[4(1+\tau^2)]$。无噪声时，剩余就是布朗桥的路径积分，其核积分在练习 5.5 算得 $1/12$，与 $1/3-1/4$ 一致。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** $K$ 是所有闭集 $\{x:\sum_{j=1}^N j^2x_j^2\le4\}$ 的交，所以闭。它满足 $\|x\|\le2$，而
$$
\sum_{j>m}x_j^2\le (m+1)^{-2}\sum_{j>m}j^2 x_j^2\le 4/(m+1)^2.
$$
点 $2e_{m+1}/(m+1)$ 属于 $K$，达到尾范数 $2/(m+1)$，故这正是上确界。尾范数上确界趋零，按命题 7.1 得紧性。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 对固定 $m$，当 $n>m$ 两种取值的投影都是零，故极限是零点质量，与符号的权重无关。若某子列有弱极限 $X$，连续投影使 $P_mX=0$ 几乎处处对每个 $m$ 成立。可数交仍是全概率事件，故 $X=0$ 几乎处处。可是有界连续测试函数 $f(x)=\min(1,\|x\|)$ 在全体 $X_n$ 的位置为 $1$，在零处为 $0$，所以不可能有这样的弱极限。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 对固定 $m\ge1$，$n+1>m$ 时有 $P_mX_n=Ze_1$。记 $K=\sup_n\mathbb E|\xi_n|^2$。对 $m\ge1$，若 $n+1\le m$ 则 $Q_mX_n=0$；否则 $n\ge m$，
$$
\mathbb P(\|Q_mX_n\|>a)=\mathbb P(|\xi_n|/n>a)
\le K/(m^2a^2).
$$
于是式（7.2）成立，定理 7.4 给弱收敛；这两个计算都不需要 $Z$ 与 $\xi_n$ 独立。若 $\xi_n=n$，有限投影仍相同，但在 $n+1>m$ 时尾范数是 $1$，式（7.2）对 $a=1/2$ 失效；例如有界连续函数 $\min(1,\|Q_1x\|)$ 在这些点上恒为 $1$，在候选极限上恒为 $0$，所以原来的弱极限确实不成立。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 对 $a\ge1$，超过 $a$ 的尾范数概率为零。对 $0<a<1$，若 $n\le m$ 同样为零；若 $n>m$，它等于
$$
\frac{\sum_{j=m+1}^{n}2^{-j}}{1-2^{-n}}\le 2^{1-m}.
$$
所以式（7.2）成立。令 $X$ 取 $e_j$ 的概率为 $2^{-j}$，这些概率和为 $1$。给定 $m$，$P_mX_n$ 对 $e_1,\ldots,e_m$ 的概率分别趋于 $2^{-1},\ldots,2^{-m}$，其余落到零点，故投影律趋于 $P_mX$ 的律。定理 7.4 给 $X_n\Rightarrow X$。此处长度虽恒为一，但高坐标中分配到的概率一致衰减，并没有把整份质量搬到越来越后的方向。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 每个 $m\ge1$ 都完全保留第一基方向，所以 $Q_mX_n=0$，式（7.2）成立。但 $P_1X_n=ne_1$ 离开任何有界集合，第一投影的律不一致紧，失败的是定理 7.2 第一条。事实上任何紧集都范数有界，因此也不可能统一罩住这些确定点。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 对固定投影，$n+1$ 超过投影编号后只剩 $(\sqrt3/2)G e_1$。若有弱极限，它的各有限投影都必须和这个候选相同，所以在第一方向以外的坐标都几乎处处为零，第一坐标为方差 $3/4$ 的中心高斯。候选协方差 $C=(3/4)e_1\otimes e_1$ 的迹为 $3/4$，而 $\operatorname{tr}C_n=1$，故没有该弱极限。在 $(e_1,e_{n+1})$ 平面上，
$$
C_n-C=\begin{pmatrix}0&\sqrt3/4\\ \sqrt3/4&1/4\end{pmatrix},
$$
其特征值为 $(1+\sqrt{13})/8$ 与 $(1-\sqrt{13})/8$，其余方向为零。对自伴矩阵，奇异值是特征值的绝对值，故 $\|C_n-C\|_1=\sqrt{13}/4$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** $C-C_n$ 为正算子，只有 $j>n$ 的对角元 $2^{-j}$，故迹范数为 $\sum_{j>n}2^{-j}=2^{-n}$。以同一列独立标准正态 $G_j$，令 $X=\sum_{j\ge1}2^{-j/2}G_j e_j,\ X_n=\sum_{j\le n}2^{-j/2}G_je_j$，分别实现需要的两律。由 Parseval 与求期望，$\mathbb E\|X-X_n\|^2=2^{-n}$。把截断的算子差直接认成非负的尾块，并把级数截断看成同时删去独立高斯坐标，都用了当前投影与协方差对角基一致；换任意投影时可能出现式（8.5）的跨块项。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 所有向量都在 $\operatorname{span}(e_1,e_2)$ 中；又 $\|X_n\|$ 具有同一个 $|G|$ 分布，故在这个有限维子空间取充分大的闭球即可得到共同紧集。协方差总迹对于所有 $n$ 都是 $1$。但 $\langle C_n e_1,e_1\rangle$ 在 $1$ 与 $0$ 之间交替，所以矩阵元条件失败。偶、奇子列分别恒为沿 $e_1$、$e_2$ 的高斯律，这两律不同，从而整个序列不可能弱收敛。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** $PDQ=(u\otimes v)/2$，秩一迹范数为 $1/2$。在 $(u,v)$ 平面上，$D-PDP$ 的矩阵为 $\left(\begin{smallmatrix}0&1/2\\1/2&1/2\end{smallmatrix}\right)$，其特征值是 $(1+\sqrt5)/4,(1-\sqrt5)/4$，故迹范数为 $\sqrt5/2$。头迹与尾迹均为 $1/2$，式（8.5）上界为 $1/2+2\sqrt{(1/2)(1/2)}=3/2$。尾迹单独只有 $1/2$，没有反映由 $u,v$ 两方向共享随机系数引起的跨块协方差。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 对任意有界连续 $f$，$\left|\mathbb E f(Y_n)-f(0)\right|\le 2\|f\|_\infty/n$，故 $Y_n\Rightarrow0$。其均值为零，但总方差 $\mathbb E\|Y_n\|^2=n^2(1/n)=n$，没有收敛到零。弱收敛只用有界连续函数，不能直接用平方范数；定理 8.1 的逆向利用高斯四阶矩与总迹的关系来建立一致可积，此例不具备那个高斯假设。

</div>


## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 若原协方差为 $\Sigma$，记 $U=(X+Y)/\sqrt2,\ V=(X-Y)/\sqrt2$，由独立性
$$
\operatorname{Cov}(U)=\operatorname{Cov}(V)=(\Sigma+\Sigma)/2=\Sigma,\qquad
\operatorname{Cov}(U,V)=(\Sigma-\Sigma)/2=0.
$$
联合向量仍是高斯；对任意两边的测试向量 $a,b$，$a^{\mathsf T}U+b^{\mathsf T}V$ 的方差为 $a^{\mathsf T}\Sigma a+b^{\mathsf T}\Sigma b$，故联合特征函数分解成两个边际特征函数。这个证明不用协方差逆矩阵或高斯密度，在 $\Sigma$ 奇异时仍成立。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 取 $s=1,p_0=3/4$，则 $c=\log3/[2(2+\sqrt2)^2]$。对每个变量、每个 $t\ge1$，都有 $F(t)\le(3/4)e^{-ct^2}$。共同取 $a=c/2$，对 $t\in[0,1]$ 用 $F(t)\le1$，之后用共同尾界，得
$$
\mathbb E e^{a\|X\|^2}
\le 1+\int_0^1 2at e^{at^2}dt
+\frac34\int_1^\infty 2at e^{-(c-a)t^2}dt
=e^a+\frac34 e^{-a}.
$$
右侧与具体分布无关，所以是统一上界。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** $\|X\|^2=\|v\|^2 Z^2$，因此所求积分为
$$
\frac1{\sqrt{2\pi}}\int_{\mathbb R} e^{-(1/2-a\|v\|^2)z^2}\,dz.
$$
它在 $a<1/(2\|v\|^2)$ 时有限，等号时 被积函数为常数、大于时指数随 $|z|$ 增长，均发散。Fernique 定理提供一个足够小的正参数，即可推出全部有限阶范数矩及可积尾界，并不声称该参数最优。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 对任意连续泛函 $\ell$，$\ell(X)$ 为中心正态且绝对值至多 $\|\ell\|M$。非退化正态没有有限的几乎必然上界，所以 $\ell(X)=0$ 几乎必然。选引理 9.1 的可数范数泛函，在它们各自为零的概率一事件上取可数交集，仍是概率一。此时 $\|X\|=\sup_j|\ell_j(X)|=0$，即 $X=0$。无需对整个不可数对偶空间同时取交。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 对每一条连续路径，取二进网格的左端 Riemann 和 $R_m$，几乎必然趋于 $R=\int_0^1X(t)\,dt$。每个 $R_m$ 是有限个高斯读数的线性组合，且 $|R_m|,|R|\le\|X\|_\infty$。Fernique 定理使包络的平方可积，故支配收敛还给 $L^2$ 收敛；中心性和方差均可传给极限，正态特征函数给 $R$ 为中心高斯。由于 $|X(s)X(t)|\le\|X\|_\infty^2$，Fubini 定理给
$$
\operatorname{Var}(R)=\mathbb E R^2=\int_0^1\int_0^1K(s,t)\,ds\,dt .
$$

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** $\operatorname{Cov}(X)$ 是 $(1,2,0)^{\mathsf T}(1,2,0)$，其值域为该方向的直线，已经闭合，所以由 (10.1) 就是支撑。$\|X\|_2=\sqrt5|Z|$，小球概率为 $2\Phi(r/\sqrt5)-1$。若目标向量 $x$ 第三坐标为 $z\ne0$，则半径小于 $|z|$ 的球与第三坐标为零的平面不相交，因而概率为零。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 协方差算子在奇数方向为零，在每个偶数方向乘 $2^{-j}>0$。它的值域包含所有只有有限多个偶坐标非零的序列；这些序列在闭的偶坐标子空间中稠密，故该子空间即为支撑。值域严格较小，例如偶数坐标取 $h_j=2^{-j}$、奇数坐标为零，则 $h\in\ell^2$。若 $h=Cz$，所有偶数 $j$ 必须满足 $z_j=1$，但这种 $z$ 不是 $\ell^2$ 序列。因此这个 $h$ 在支撑中而不在协方差值域中。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** $\operatorname{Var}(X_2)=1+4=5$，所以密度为 $\exp(X_2-5/2)$。第二个坐标读数的协方差方向是各坐标与 $X_2$ 的协方差列，即 $C\ell=(1,5)^{\mathsf T}$。命题 10.2 使联合均值改为 $(1,5)^{\mathsf T}$，协方差依旧是 $\begin{pmatrix}1&1\\1&5\end{pmatrix}$，因为只平移了确定向量。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** $K(s,1/2)=s/2$ 当 $s\le1/2$，而 $K(s,1/2)=(1-s)/2$ 当 $s\ge1/2$。所以所求折线是 $4K(s,1/2)$，在两端为零并在中点为一。该折线属于布朗桥支撑，一致范数下任何半径的球都有正概率；常数函数一不在支撑，因为所有布朗桥在零时刻都为零，距常数路径的范数至少为一，其半径 $1/2$ 的球就没有概率质量。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 原支撑是整个 $\ell^2$，两个平移向量都属于这个空间，所以平移后仍是整个 $\ell^2$。令 $z_j=2^{-j/2}$，则 $z\in\ell^2$，相应连续线性泛函 $\ell(x)=\langle z,x\rangle$ 满足 $(C\ell)_j=2^{-j}z_j=2^{-3j/2}=g_j$。因此平移 $g$ 的律由命题 10.2 等价于原律。对于 $h$，原律与平移律在可测事件 $\{\lim_n n^{-1}\sum_{j=1}^n2^{j/2}x_j=0\}$ 上的概率分别是一与零，因为标准化坐标分别是 $Z_j$ 和 $Z_j+1$。这直接证明奇异，虽不能用支撑来区分。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 分两段积分，
$$
(C1)(t)=\int_0^t s\,ds+\int_t^1t\,ds=t-\frac{t^2}{2}.
$$
它在 $0$ 的值是零，导数为 $1-t$，在 $1$ 的导数是零，二阶导数等于 $-1=-f$。但在 $1$ 的函数值为 $1/2$，显然不是零。末端约束是导数，而不是值，所以不能直接套两端都为零的正弦基。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** $e_1''=-(\pi/2)^2 e_1$，且 $e_1(0)=0,e_1'(1)=0$。取 $\lambda=4/\pi^2$，令 $D=Ce_1-\lambda e_1$，则 $D''=0$、$D(0)=D'(1)=0$，只能 $D=0$，验证了特征方程。又
$\int_0^1 e_1(t)^2dt=\int_0^1(1-\cos\pi t)dt=1$，所以是单位范数。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 对 $x>1/2$，函数 $(x-1/2)^{-2}$ 递减，故
$$
\int_{N+1}^{\infty}(x-1/2)^{-2}dx
\le\sum_{k>N}(k-1/2)^{-2}
\le\int_N^\infty(x-1/2)^{-2}dx.
$$
计算两边积分再乘 $\pi^{-2}$ 即得上下界。平方积分误差的期望约为 $1/(\pi^2N)$，其均方根（$\sqrt{\mathbb E\|B-B_N\|_2^2}$）量级为 $N^{-1/2}$。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** $e_k(1)=\sqrt2(-1)^{k-1}$，故终点均方误差为 $\sum_{k>N}\lambda_k e_k(1)^2=2\sum_{k>N}\lambda_k$。其中 $2$ 来自每个归一化振型在该点的平方值，平方积分的期望误差则对 $t$ 积分，每个振型的积分为一。这是先求期望后的比较；一条随机路径上若多个谐波在终点抵消，终点误差仍可能很小。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 因 $\operatorname{Cov}(B(1),B(t))=t$，
$$
\operatorname{Cov}(B(1),Z_k)
=\omega_k\sqrt2\int_0^1 t\sin(\omega_k t)\,dt
=\frac{\sqrt2(-1)^{k-1}}{\omega_k}.
$$
分部积分时使用 $\cos\omega_k=0$ 和 $\sin\omega_k=(-1)^{k-1}$。这个协方差不为零，故任意一个 $Z_k$ 都不与终值独立。各系数间的独立只说不同振型系数，不说明它们与另一个路径函数独立；终值也是这条布朗路径的读数。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** $\operatorname{Cov}(B(t),B(1))=t$、$\operatorname{Var}(B(1))=1$，所以
$\operatorname{Cov}(B(t)-tB(1),B(1))=t-t=0$。二者联合高斯，因此协方差为零推出独立；一般不联合高斯的变量不能使用这一步。给定终点 $b$，$B(t)$ 的条件律是独立的 $G(t)$ 平移 $tb$，所以条件均值为 $tb$，条件方差为 $K_G(t,t)=t-t^2$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 布朗运动的最大特征值为 $4/\pi^2$，布朗桥的最大特征值为 $1/\pi^2$，比值为 $4$。总平方能量期望依次为 $1/2,1/6$，比值为 $3$。总能量把所有谱方向加起来，不只取最大的方向；本例中各阶特征值的比为 $k^2/(k-1/2)^2$，随 $k$ 变化，因此总和的比不等于第一项的比。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 两个中心联合高斯变量 $X,Y$ 有 $\operatorname{Cov}(X^2,Y^2)=2\operatorname{Cov}(X,Y)^2$。例如 $\operatorname{Var}(X)>0$ 时把 $Y$ 写为 $aX$ 加独立中心高斯余项；独立项的交叉协方差为零，再用 $\operatorname{Var}(X^2)=2\operatorname{Var}(X)^2$。这给出核平方前的因子二。将积分按 $s<t$ 和 $t<s$ 拆开，另乘对称因子二，所以
$$
\operatorname{Var}\!\left(\int_0^1G(t)^2dt\right)
=4\int_0^1(1-t)^2\int_0^t s^2\,ds\,dt
=\frac43\left(\frac14-\frac25+\frac16\right)=\frac1{45}.
$$
这些二次型可积，因为在有限区间上高斯四阶矩有统一界。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 有符号面积是中心高斯过程的一次线性积分，所以仍为中心正态；方差为
$$
\int_0^1\int_0^1(\min(s,t)-st)\,ds\,dt
=\frac13-\frac14=\frac1{12}.
$$
第一项由两块三角形加总，第二项分离成两个 $\int_0^1t\,dt$。平方积分 $A$ 是二次而非线性函数，且总为非负、方差 $1/45$ 非零；非退化高斯在整个实轴上都有正密度，所以不可能具有此分布。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** 第一特征值 $\gamma_1=\pi^{-2}$，故 $\mathbb E e^{zA}$ 对 $0<z<\pi^2/2$ 有限。到 $z=\pi^2/2$ 时，第一项的 $e^{z\gamma_1\xi_1^2}$ 已恰好抵消正态密度的平方指数衰减，积分发散；更大 $z$ 也发散。仅一阶矩有限不够，例如在 $x\ge1$ 上密度为 $2x^{-3}$ 的随机变量均值有限，但任意正的指数矩都无限。这里的边界来自高斯谱乘积，而不只是 $A$ 具有某个有限均值。

</div>


## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 记 $p=1/2$、$q_j=p+\varepsilon_j$。亲和度为
$$
h_j=\sqrt{pq_j}+\sqrt{(1-p)(1-q_j)}
=\tfrac12(\sqrt{1+2\varepsilon_j}+\sqrt{1-2\varepsilon_j}).
$$
而 $2(1-h_j)=(\sqrt p-\sqrt{q_j})^2+(\sqrt{1-p}-\sqrt{1-q_j})^2$。每个平方差可写成 $\varepsilon_j^2$ 除以两个平方根之和的平方；因有关概率都在 $[1/4,3/4]$，分母有统一正下界和有限上界。所以 $1-h_j$ 与 $\varepsilon_j^2$ 互为常数倍的上下界。定理 13.1 和例题 13.2 给所要充要条件。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 两组各坐标的亲和度是同一个常数 $h<1$，所以 $H_n=h^n\to0$；定理立即给奇异性。也可取「前 $n$ 次成功频率趋于 $1/2$」的事件。强大数律给它在公平模型下概率一，而在另一个模型下，频率几乎必然趋于 $q\ne1/2$，所以该事件的概率为零。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 对 $n\ge m$，$L_n=L_m=\prod_{j=1}^m\ell_j$。因此全序列的密度就是 $L_m$；可直接在有限柱集上核对它对 $P$ 积分给 $Q$，再用测度唯一性推广。若第 $j$ 个变动坐标的似然比几乎处处位于 $[a_j,b_j]$、$0<a_j\le b_j<\infty$，全密度便位于 $[\prod_{j\le m}a_j,\prod_{j\le m}b_j]$。这里只乘有限项，所以两个界仍为正和有限。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 在 $P^{(n)}$ 下用密度 $L_n$，可取事件 $\{L_n\ge1\}$ 得
$$
d_{\rm TV}=\tfrac12\mathbb E_P|L_n-1|
         =1-\mathbb E_P\min(1,L_n).
$$
由 $\min(1,L_n)\le\sqrt{L_n}$ 得下界。对 $|L_n-1|=|\sqrt{L_n}-1|(\sqrt{L_n}+1)$ 用 Cauchy–Schwarz，两个平方积分分别为 $2-2H_n$ 与 $2+2H_n$；除以二得上界。特别地，当有限维的亲和度趋零，整个乘积模型的奇异会在越来越长的观察窗口中表现为总变差距离趋一。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 对每个固定 $m$，偏硬币尾部的频率由大数律几乎必然趋于偏硬币成功率，而公平模型的频率趋于 $1/2$。前 $m$ 位不会影响极限，故两律对每个 $m$ 都奇异。另一方面，在乘积空间取距离 $d(x,y)=\sum_{j\ge1}2^{-j}|x_j-y_j|$。把两份样本的前 $m$ 位耦合为完全相同，则 $d(x,y)\le2^{-m}$。乘积空间在此度量下紧，任意有界连续测试函数一致连续，因而其在两律下的期望之差趋零。故有弱收敛，但总变差距离始终为一。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 两边的方差都可加，且 $r_j-1=j^{-\alpha}$，没有均值差。由（14.2），需要 $\sum_jj^{-2\alpha}<\infty$，故 $\alpha>1/2$ 时等价，$0<\alpha\le1/2$ 时奇异。方差改变量本身的绝对可和不能替代相对平方条件。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 均值向量在 $H$ 中需要 $\sum_jj^{-2\gamma}<\infty$，即 $\gamma>1/2$。在这一范围，方差比恒为一，而第二个判据是 $\sum_j j^{2-2\gamma}<\infty$。所以 $\gamma>3/2$ 时等价，$1/2<\gamma\le3/2$ 时奇异。若 $\gamma\le1/2$，给定均值不在这个 Hilbert 空间中，不属于本题设定下的第二个高斯随机元。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 对 $x\in H$ 写 $x_j=\langle x,e_j\rangle$。取事件
$$
A=\left\{x:\lim_{N\to\infty}\frac1N\sum_{j=1}^N\frac{x_j^2}{s_j^2}=1\right\}.
$$
它是坐标可测事件。第一律下各项为独立标准正态的平方，平均由强大数律趋于一；第二律下各项是标准正态平方的 $r$ 倍，平均趋于 $r\ne1$。故 $P_H(A)=1,Q_H(A)=0$，直接给出奇异性。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 除第一坐标外，亲和度全为一。因为第一坐标两方差均为一，式（14.1）给全亲和度 $H=e^{-d^2/8}$。全密度只由第一坐标决定，因此总变差距离等于第一坐标的总变差距离，练习 13.4 的界给
$$
1-e^{-d^2/8}\le d_{\rm TV}(P_H,Q_H)\le\sqrt{1-e^{-d^2/4}} .
$$
$d=0$ 时，两个界和实际距离都为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 写 $\varepsilon_j=j^{-\alpha}$。第 $j$ 对坐标的相对方差比为 $1+\varepsilon_j$ 与 $1/(1+\varepsilon_j)$。它们离一的偏差平方和为
$$
\varepsilon_j^2+\frac{\varepsilon_j^2}{(1+\varepsilon_j)^2}.
$$
因为 $0<\varepsilon_j\le1$，总和可加当且仅当 $\sum_j j^{-2\alpha}<\infty$。均值不变，故 $\alpha>1/2$ 时等价，$0<\alpha\le1/2$ 时奇异。两个协方差虽由一个正交置换互相共轭，但概率律作用于固定的坐标空间；无序的特征值表并未记录哪一方向承担哪一个方差。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解答 15.1。** 由 $X_1^3=H_3(X_1)+3X_1$、$X_1X_2^2=X_1H_2(X_2)+X_1$，得 $F_1=4X_1$、$F_3=H_3(X_1)+X_1H_2(X_2)$。后三阶两项正交，平方范数分别为 $3!=6$ 和 $1\cdot2!=2$，所以 $\operatorname{Var}(F)=16+8=24$，$\mathcal E(F)=16+3\cdot8=40$。而 $P_tF=e^{-t}F_1+e^{-3t}F_3$。另由普通求导，$\partial_1F=3X_1^2+X_2^2$、$\partial_2F=2X_1X_2$，平方积分分别为 $36,4$，核对能量公式。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解答 15.2。** 每个 $X_j^2-1$ 均在第 $2$ 层，平方范数为 $2$，而不同坐标的项正交。故级数在 $L^2$ 收敛且仍在第 $2$ 层，$\|F\|_2^2=2\sum_{j\ge1}4^{-j}=2/3$，$\mathcal E(F)=4/3$，$LF=-2F$。前 $n$ 项删掉的平方误差为 $2\sum_{j>n}4^{-j}=2\cdot4^{-n}/3$。这些量均由平方和控制，不需要整个原始读数序列属于 $\ell^2$。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解答 15.3。** 各项分属不同层，范数平方级数为 $\sum_n n^{-3}<\infty$，能量级数为 $\sum_n n^{-2}<\infty$，但生成元要求的级数为 $\sum_n 1/n=\infty$，所以零时导数在 $L^2$ 不存在。任意 $t>0$ 后，第 $n$ 阶系数多了 $e^{-nt}$；平方加权和变为 $\sum_n e^{-2nt}/n<\infty$，因此 $P_tF$ 已进入 $L$ 的定义域。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解答 15.4。** 条件于 $X$ 的第二观测平均为 $P_tG(X)$，先在有限坐标函数上按定义即得，一般函数由平方积分逼近和 Cauchy–Schwarz 延伸。因此
$$
\operatorname{Cov}(F(X),G(Z))=\sum_{k\ge1}e^{-kt}\langle F_k,G_k\rangle
$$
（这里取实值统计量）。绝对收敛来自层系数的 Cauchy–Schwarz。若仅可能从 $m\ge1$ 阶开始，则绝对值至多 $e^{-mt}\,\sqrt{\operatorname{Var}(F)\operatorname{Var}(G)}$。当 $F=G=h_m(X_1)$ 时取等，故指数不能统一加大。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解答 15.5。** $Q=\sum_j a_j X_j^2=\sum_ja_j+\sum_j a_j H_2(X_j)$，后一个中心化级数在 $L^2$ 收敛，因为 $\sum a_j^2<\infty$，它也与非负部分和的几乎处处极限相同（用一条 $L^2$ 收敛子列）。均值为 $\sum_j a_j$，方差为 $2\sum_j a_j^2$，能量为 $4\sum_j a_j^2$；$P_tQ=E Q+e^{-2t}(Q-EQ)$。不独立时平方读数的交叉协方差不能删去，乘积坐标的平均也不再由各自边缘分布唯一指定。例如两个各有方差 $1$ 的标准高斯读数完全相同，则平方和的方差是 $8$ 而不是 $4$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解答 16.1。** 此时 $q-1=4$、$p-1=1/2$，所以 $4\le e^{2t}/2$ 等价于 $t\ge(\log 8)/2$。等 $\log2$ 时，$e^{2t}=4$，故最大指数为 $1+4/2=3$。不能用两段不同的操作规避这个起点：分开的两段对应的是同一半群的总时间，阈值失败时指数试验函数仍然给无界比值。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解答 16.2。** $a=e^{-t}$ 时，独立向量 Gaussian 指数矩给
$$
P_tf_\ell(x)=\exp\big(a\,\ell\cdot x+(1-a^2)|\ell|^2/2\big),\qquad
\frac{\|P_tf_\ell\|_q}{\|f_\ell\|_p}
=\exp\big(|\ell|^2[(q-1)a^2-(p-1)]/2\big).
$$
当 $\ell=0$，两边是同一个常数；当 $\ell\ne0$，取等恰在边界 $(q-1)a^2=p-1$。若 $\ell\ne0$ 且 $t<\infty$，则 $a>0$，$a\,\ell\cdot X$ 的标准差非零，对所有阈值的上尾都有正质量；因此指数函数的本质上确界无穷。而输入的任意有限 $p$ 范数都有限。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解答 16.3。** 由 $E X_1^2=1,E X_1^4=3$ 得 $\|F\|_2=\sqrt2$。再用偶矩 $E X_1^6=15,E X_1^8=105$（可由高斯分部积分递推），得
$$
E F^4=105-4\cdot 15+6\cdot 3-4+1=60.
$$
所以 $\|F\|_4=60^{1/4}$，小于二阶层的一般界 $3\sqrt2$。直接把 $e^{\theta(x^2-1)}$ 乘高斯密度，指数的二次系数为 $\theta-1/2$，故恰在 $\theta<1/2$ 时可积，值为 $e^{-\theta}(1-2\theta)^{-1/2}$；边界时剩常量密度，积分也发散。有限阶幂被高斯尾压住，指数则可能抵消甚至反转这条尾巴。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解答 16.4。** 每一项都有均值零和方差 $2$，不同坐标正交。因此 $S_N$ 在第 $2$ 层且 $\|S_N\|_2=1$。推论 16.4 对 $u\ge2e$ 给 $\mu(|S_N|\ge u)\le e^{-u/e}$，与 $N$ 无关。固定 $N$ 时，因其余平方非负，有 $S_N\ge(X_1^2-N)/\sqrt{2N}$。令 $R=(N+\sqrt{2N}u)^{1/2}$，则上尾至少为 $\mathbb P(X_1\in[R,R+1])\ge (2\pi)^{-1/2}e^{-(R+1)^2/2}$，它的对数只以 $u$ 的一次量级下降，排除固定正 $c$ 的上尾 $e^{-c u^2}$。这里下界只研究固定 $N$ 的深尾，不否认其他区间的近高斯波动。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解答 16.5。** 令 $G=\sum_{k\ge0} b^kF_k$，由给定的平方和及正交性，$G$ 在 $L^2$ 收敛且 $\|G\|_2^2=\sum_k b^{2k}\|F_k\|_2^2$。取 $t=\log b$，上一章的衰减公式给 $P_tG=F$。定理 16.2 把 $G$ 从 $L^2$ 平均到 $L^{1+b^2}$，于是
$$
\|F\|_{1+b^2}\le \left(\sum_k b^{2k}\|F_k\|_2^2\right)^{1/2}.
$$
这个证明先把全部层一起放进一个平方范数，不必逐层用三角不等式增加一个绝对求和条件。

</div>


## 第十七章

[返回本章](17_gaussian_isoperimetric_profile_and_semigroup.md)

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

令 $u=\Phi^{-1}(p)$，则 $du/dp=1/\phi(u)$，所以 $I'(p)=\phi'(u)/\phi(u)=-u$，再微分得 $I''(p)=-1/\phi(u)=-1/I(p)$。正态对称性给 $\Phi^{-1}(1-p)=-u$、$\phi(-u)=\phi(u)$，所以轮廓左右对称。因凹性且 $I'(1/2)=0$，切线给 $I(p)\le I(1/2)=1/\sqrt{2\pi}$，内部只有 $p=1/2$ 取等，端点也严格小。若 $f=c$ 为常数（$c\in[0,1]$），两边都等于 $I(c)$；此处不要求 $c=1/2$，因为比较的不是切线上界。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

写 $B=1+x_1-x_2/2$。Mehler 代入后的正态噪声方差为 $(3/4)(2^2+(-1)^2)=15/4$。用独立标准正态与这项比较得 $P_t f=\Phi(2B/\sqrt{19})$。把原式中的常数 $1$ 视为可变参数，对它微分，即
$$
 P_t I(f)=(2/\sqrt{19})\,\phi(2B/\sqrt{19}).
$$
同时 $|\nabla f|^2=5 I(f)^2$。正确系数 $3/4$ 把上式乘以 $\sqrt{19}/2$，两边相等；若换成 $1/2$，右端改乘 $\sqrt{1+5/2}$，比原右端小，比例为 $\sqrt{14/19}$。因为每个有限 $x$ 都有 $\phi(2B/\sqrt{19})>0$，故处处严格违背局部不等式。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

取 $a=\Phi^{-1}(1-p)$，$k(z)=1_{\{z>a\}}$。$E k(Z)=p$，且对每个 $z$ 有 $(z-a)(g(z)-k(z))\le0$。因此消掉等平均的常数项后，
$$
 E[Zg(Z)]\le E[Zk(Z)]=\int_a^\infty z\phi(z)\,dz=\phi(a)=I(p).
$$
对单位 $u$、$Y\sim\gamma_d$，从 Mehler 转移密度对 $x$ 求方向导数得
$$
 u\cdot\nabla P_t f(x)
 ={e^{-t}\over\sqrt{1-e^{-2t}}}\;
 E[(u\cdot Y)f(e^{-t}x+\sqrt{1-e^{-2t}}Y)] .
$$
求导可在固定 $x$ 邻域用有可积一阶矩的高斯密度上界控制，$f$ 只需有界。条件于 $Z=u\cdot Y$，被乘因数的条件均值是 $[0,1]$ 值函数，整体平均为 $P_t f(x)$，于是可用一维估计。若平均为 $0$ 或 $1$，因数几乎必为相应常数，导数为零。对 $u$ 取上确界得模长界。半空间指标达到该界，因为沿法线方向的条件均值正是阈值指标；常数也给平凡的零梯度边界情形（值 $0,1$）。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

极坐标中半径密度为 $s e^{-s^2/2}$（$s\ge0$），所以 $1-e^{-R^2/2}=1/2$，即 $R=\sqrt{2\log 2}$。闭距离扩张是半径 $R+r$ 的圆盘，给
$$
 m(r)=1-e^{-(R+r)^2/2},\qquad m'(0)=R/2=\sqrt{(\log 2)/2}.
$$
同质量半空间的增长率为 $1/\sqrt{2\pi}$。因为 $\log2=\int_1^2 dt/t>1/2$、$\pi>2$，有 $\log2>1/\pi$；比较两边平方得圆盘的增长率严格更大。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

扩张是 $|x_1|\le a+r$，故 $m(r)=2\Phi(a+r)-1$。令 $s=1-\Phi(a+r)$，则 $0<s<1/2$，由对称性和严格凹性 $I(m(r))=I(2s)<2I(s)=2\phi(a+r)=m'(r)$。这里严格性来自 $s$ 是 $0$ 和 $2s$ 的中点，且 $I(0)=0$。故 $\Phi^{-1}(m(r))$ 的导数始终大于 $1$，从零到任意正 $r$ 积分得 $\Phi^{-1}(m(r))>\Phi^{-1}(m(0))+r$。对两边取 $\Phi$，右边就是原质量相同的半空间的扩张质量。

</div>

## 第十八章

[返回本章](18_product_gaussian_enlargement_and_hilbert_concentration.md)

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

每个坐标区间是紧集，可数乘积仍紧（亦可逐坐标抽子列后取对角子列）。令 $p_j=\Pr(|Z|>j)$。Chernoff 法给 $p_j\le2e^{-j^2/2}$，所以 $\sum_jp_j<\infty$；每个 $1-p_j>0$，而足够大的 $j$ 有 $-\log(1-p_j)\le2p_j$，故 $\mu(K)=\prod_j(1-p_j)>0$。在第 $j$ 坐标，离 $[-j,j]$ 最近的点把 $x_j$ 截到该区间内，误差绝对值恰为 $(|x_j|-j)_+$。因此
$$
 x\in K+B_2(r)\quad\Longleftrightarrow\quad
 \sum_{j\ge1} (|x_j|-j)_+^2\le r^2.
$$
必要性来自逐坐标最小代价，充分性由同时取所有坐标截断点实现。若和发散，则不存在有限预算的见证。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

$S=\bigcup_m\bigcap_{j>m}\{x_j=0\}$ 是 Borel 集。给定任何前 $n$ 项，令其余坐标为零，便得到 $\pi_nS=\mathbb R^n$。$S$ 与 $B_2(r)$ 均包含于 $\ell^2$。反过来，对任意平方可和的 $x$，可取前段截断 $y\in S$ 使 $\|x-y\|_2\le r$，因此当 $r>0$ 时扩张恰为 $\ell^2$。在乘积正态下，独立事件 $\{|X_j|>1\}$ 有共同的正概率，第二 Borel–Cantelli 引理给无穷多次发生，平方和发散，所以扩张概率为零。$r=0$ 时扩张是 $S$ 本身，严格小于 $\ell^2$，概率仍为零。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

普通范数下梯度为 $u=e_2+e_3$，Lipschitz 常数 $\sqrt2$，而 $\sqrt{\|Q\|}=1/2$，故通用尺度为 $1/\sqrt2$。精确尺度是
$$
 L=\|Q^{1/2}u\|=\sqrt{4^{-2}+4^{-3}}=\sqrt5/8.
$$
预算见证取 $v=Q^{1/2}u/L$ 为单位输入，实际位移 $h=Q^{1/2}v=Qu/L=((1/16)e_2+(1/64)e_3)/L$；其位移范数为 $1$，$f(h)=L$。$f(X)\sim N(0,L^2)$，故所求宽度为 $L[\Phi^{-1}(0.9)-\Phi^{-1}(0.1)]=(\sqrt5/4)\Phi^{-1}(0.9)$。其正态分位宽恰好达到用精确尺度所得的界，不能用更小尺度统一覆盖这些分位点。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

两个最大值之差的绝对值至多两坐标改变量绝对值的最大者，后者不超过 $\|h\|_2$。第一坐标严格领先时单独向上移第一坐标即达等号，所以最小常数是 $1$。独立性给 $\mu(F\le s)=\Phi(s)^2$，故 $q_p=\Phi^{-1}(\sqrt p)$。实际宽度为 $\Phi^{-1}(\sqrt b)-\Phi^{-1}(\sqrt a)$，本章上界为 $\Phi^{-1}(b)-\Phi^{-1}(a)$。比较也可直接用第十八章的集合扩张：从两个坐标都 $\le s$ 出发，移动预算 $r$ 的点一定落在两个坐标都 $\le s+r$ 的方框，因而后者质量达到所需下界。中位数 $m=\Phi^{-1}(1/\sqrt2)$，精确右尾为 $1-\Phi(m+r)^2$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

$Q^{1/2}=\operatorname{diag}(3,1,0)$，故可达位移为 $(h_1,h_2,0)$，其最小原像取第三坐标零，范数 $\sqrt{h_1^2/9+h_2^2}$。$X_3=5$ 几乎必然，$X_1,X_2$ 是相互独立的中心正态，方差分别为 $9$ 和 $1$。所以 $f(X)\sim N(500,13)$，中位数为 $500$，精确尺度 $\sqrt{13}$；第三坐标的系数 $100$ 不改变方差。位移扩张无法移动第三坐标，仍为 $\{z_3\le4\}$，质量为零。欧氏闭半径 $1$ 的扩张却是 $\{z_3\le5\}$，质量为一。两种扩张使用的是不同的预算。

</div>

## 第十九章

[返回本章](19_infinite_gaussian_observations_and_bayes_risk.md)

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

观测方差为 $4\cdot4+4=20$，观测与信号的协方差为 $-8$，故条件均值是 $-2y/5$。条件方差由把投影成分扣除而得，
$$
 v=4-\frac{(-8)^2}{20}=\frac45 .
$$
均值估计量的方差是 $(2/5)^2\cdot20=16/5$。两者相加得 $4$，回到原信号方差。负号说明读数取反会翻转条件估计方向，但不改变解释的方差。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

奇数坐标不能观测，$r_j=1$；偶数坐标的信噪比为一，$r_j=a_j=1/2$。偶数方差总和是 $\sum_{k\ge1}2^{-2k}=1/3$，其余是 $2/3$，因而
$$
 R_\infty=\frac23+\frac12\cdot\frac13=\frac56,
 \qquad E\|m(Y)\|^2=\frac16.
$$
缩噪后偶数方差的保留比例为 $\varepsilon^2/(1+\varepsilon^2)$，所以风险为 $2/3+\varepsilon^2/[3(1+\varepsilon^2)]$，极限是 $2/3$。奇数方向的读数再精确也不透露信号。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

事件 $\{|\xi_j|>1\}$ 相互独立、具有共同的正概率，因此由第二 Borel–Cantelli 引理发生无穷多次，给 $\xi\notin\ell^2$ 几乎必然。信号 $X\in\ell^2$；若 $Y=X+\xi$ 也在 $\ell^2$，则 $\xi=Y-X$ 必在 $\ell^2$，矛盾。另一方面，
$$
 \sum_j E[m_j(Y)^2]=\sum_j\frac{\lambda_j^2}{1+\lambda_j}
 \le\sum_j\lambda_j<\infty.
$$
Tonelli 给 $m(Y)\in\ell^2$ 几乎必然。条件律只需以乘积 Borel 数据为输入，构造出的输出是合法的信号空间随机元；输入输出不是同一个空间。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

每个坐标剩下原方差的四分之一，全观测风险为 $1/4$。前 $N$ 个按四分之一计，后段全计，给
$$
 R_N=\frac14(1-2^{-N})+2^{-N}=\frac14+\frac34\,2^{-N}.
$$
缺口不超过 $1/100$ 等价于 $2^N\ge75$；$2^6=64$、$2^7=128$，因此最少读七个。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

由（19.7）速率已经是 $\varepsilon$。令 $h=\varepsilon^{1/3}$，可将精确和写成 Riemann 和：
$$
 \frac{R_\infty(\varepsilon)}{\varepsilon}
  =h\sum_{j\ge1}f(hj),\qquad f(t)=\frac{t^2}{1+t^6}.
$$
对每个固定 $A\ge2$，$[0,A]$ 上的该和因连续性收敛到积分。右尾用 $f(t)\le t^{-4}$：对 $h\le1$，若 $J=\lfloor A/h\rfloor$，则 $h\sum_{j>J}(hj)^{-4}\le\int_{hJ}^\infty t^{-4}\,dt\le 1/[3(A-1)^3]$，故可以随后让 $A\to\infty$。在积分中代换 $u=t^3$，得到 $\tfrac13\int_0^\infty (1+u^2)^{-1}\,du=\pi/6$。这给出了速率前的常数。

</div>

## 第二十章

[返回本章](20_gaussian_posterior_equivalence_and_information.md)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

只有前两项非零，因此互信息是 $\tfrac12(\log 4+\log9)=\log 6$。这两项的方差缩减比例依次为 $3/4$ 和 $8/9$，故
$$
 \mathrm{KL}(\mu_y\|\mu)
 =\log6-\frac{59}{72}
 +\frac12\left(\frac{m_1(y)^2}{\lambda_1}+\frac{m_2(y)^2}{\lambda_2}\right).
$$
括号内的期望是 $3/4+8/9=59/36$，刚好抵消常数里的扣除项。也就是说，互信息是这个依赖数据的相对熵的平均值，不是每次更新的精确熵代价。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

$q_j=j^{-\gamma}\le1$，所以 $q_j/2\le a_j\le q_j$。中心取零时，由对角判据，两律等价当且仅当 $\sum_jj^{-2\gamma}<\infty$，即 $\gamma>1/2$；其余情况下奇异。实际后验几乎必然等价当且仅当 $\sum_jj^{-\gamma}<\infty$，即 $\gamma>1$。在 $1/2<\gamma\le1$，全零数据给公式版本的均值为零，所以这个版本在该点确与先验等价。该点概率为零（已经包含于第一个非退化正态读数恰为零的事件），条件律在此可以改版本；结果不违背几乎处处的定理。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

每个坐标都有 $q_j=\varepsilon^{-2}$，方差保留比例为 $\varepsilon^2/(1+\varepsilon^2)$，因此
$$
 R_\infty=\frac{\varepsilon^2}{1+\varepsilon^2}\sum_{j\ge1}2^{-j}
 =\frac{\varepsilon^2}{1+\varepsilon^2}.
$$
取 $\varepsilon$ 足够小便可使风险任意小。但对每个固定的 $\varepsilon>0$，无穷多个信噪比是同一个正常数，$\sum_jq_j=\infty$。定理 20.1 给出奇异性，而（20.3）是同一个正数无穷次相加。风险平均时乘了迅速衰减的 $\lambda_j$，信息计算没有这一因子。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

这里 $q_j=j^{-2}$，$b_j\ne0$，$k_j=b_j\lambda_j/(1+j^{-2})$ 不为零。取 $y_j=\sqrt{\lambda_j}\,j^{-1/3}/k_j$，则 $m_j(y)=\sqrt{\lambda_j}\,j^{-1/3}$，确在 $H$ 中，因为其平方和不超过 $\sum_j2^{-j}$。方差变化满足 $\sum a_j^2<\infty$；但 $\sum_jm_j(y)^2/\lambda_j=\sum_jj^{-2/3}=\infty$，所以此点的后验版本与先验奇异，条件相对熵无穷。互信息却有限，因为 $\sum_jq_j<\infty$，而这一个指定数据值是零概率点，且不同的正则条件律版本可以在这里不同。它说明不能把几乎处处的等价表述加强为对每个形式上允许的数据值都等价。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

对任意 $x\ge0$，积分 $\log(1+x)=\int_0^x (1+t)^{-1}\,dt$，用 $1-t\le (1+t)^{-1}\le1$ 得 $x-x^2/2\le\log(1+x)\le x$。分别将 $x=c2^{-j}$ 代入并对 $j>N$ 求和；$\sum_{j>N}2^{-j}=2^{-N}$，$\sum_{j>N}4^{-j}=4^{-N}/3$。再乘以互信息公式的 $1/2$，恰是所需界。误差的量级为 $4^{-N}$，故缺口首项是 $\tfrac c2\,2^{-N}$。

</div>


## 第二十一章

[返回本章](21_brownian_l2_small_ball_and_laplace_steepening.md)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

令 $z=\sqrt{2s}$，利用 $\log\cosh z=z^2/2-z^4/12+O(z^6)$、$\log(\sinh z/z)=z^2/6-z^4/180+O(z^6)$，得到
$$
 \log\phi_W(s)=-s/2+s^2/6+O(s^3),\qquad
 \log\phi_G(s)=-s/6+s^2/90+O(s^3).
$$
负一次系数是均值，二次系数的两倍是方差。运动的均值、方差为 $1/2,1/3$，桥为 $1/6,1/45$。均值大幅改变，然而小尾的对数首项取决于 $s\to\infty$，不能只从 $s=0$ 的这些系数读取；它们在（21.3）恰好相同。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

过程 $W(Tu)$ 作为 $u\in[0,1]$ 上的函数，与 $\sqrt T W(u)$ 同律。钉在 $T$ 的桥 $W(Tu)-u W(T)$ 同样与 $\sqrt T G(u)$ 同律。在积分换元 $t=Tu$ 时又有 $dt=T\,du$，故 $[0,T]$ 上的平方积分与 $T^2 X_V$ 同律，而 $L^2$ 范数与 $T\|V\|_2$ 同律。$P(\|V\|_{L^2[0,T]}\le\varepsilon)$ 于是等于 $P(\|V\|_{L^2[0,1]}\le\varepsilon/T)$；乘 $\varepsilon^2$ 取对数极限为 $-T^2/8$。若先用时间长度归一化能量，则定义不同，不应套用这个系数。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

设 $Y_k=\sqrt{\lambda_k}N_k$。事件就是 $Y$ 进半径 $\varepsilon$ 的 Euclidean 球，$Y$ 的联合密度在零连续且为 $(2\pi)^{-m/2}\prod_k\lambda_k^{-1/2}>0$。令 $Y=\varepsilon z$，积分的首项为这个密度乘单位球体积再乘 $\varepsilon^m$。因而固定 $m$ 时 $\varepsilon^2\log P(X_m\le\varepsilon^2)\to0$。这没有得到（21.3）的非零指数；必须随半径缩小保留越来越多坐标，不能交换固定截断与小球极限。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

平方能量 $X$ 是 $d$ 个独立的 $X_W$ 的和，所以 $\phi(s)=\phi_W(s)^d$，$\log\phi(s)/\sqrt s\to-d/\sqrt2$。引理 21.2 给 $\varepsilon^2\log P(X\le\varepsilon^2)\to-d^2/8$。若只让每个坐标都有独立的半径 $\varepsilon$，那是方盒式条件，允许总能量达 $d\varepsilon^2$；真正的能量条件要分摊同一 $\varepsilon^2$，所以不能把每个半径都保持不变然后乘概率。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

对 $s>0$ 有 $E_s X_W=-\phi_W'(s)/\phi_W(s)$；可在局部正 $s$ 处由 $X e^{-sX}$ 有界交换积分和导数。由 $\log\phi_W=-(1/2)\log\cosh\sqrt{2s}$，
$$
 E_s X_W=\frac{\tanh\sqrt{2s}}{2\sqrt{2s}}.
$$
因此 $\sqrt{s}E_sX_W\to1/(2\sqrt2)=a/2$，与负倾斜下 $\sqrt s X_W$ 的集中位置一致。这一核对不是只靠期望就声称有集中，而是与引理的双侧指数估计吻合。

</div>

## 第二十二章

[返回本章](22_brownian_uniform_small_ball_and_killed_heat_kernel.md)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

在 $(0,L)$ 上的正交函数为 $\sqrt{2/L}\sin(j\pi y/L)$，到时刻一的衰减系数为 $e^{-j^2\pi^2/(2L^2)}$。积分终点后偶数项为零，奇数项的正弦积分为 $2L/(j\pi)$，故
$$
 P_{\alpha L}(\tau>1)=\frac4\pi\sum_{j\ge1,\ j\ {\rm odd}}
       \frac{\sin(j\pi\alpha)}j e^{-j^2\pi^2/(2L^2)}
 \sim \frac4\pi\sin(\pi\alpha)e^{-\pi^2/(2L^2)} .
$$
固定内点比例保证第一个正弦严格为正，剩余项由更快的指数率控制。若初点落在边界，第一项也消失，问题不再处于此固定内点情形。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

置 $L=(a+b)\varepsilon$、$\alpha=a/(a+b)$。将区间平移到 $(0,L)$，起点和指定终点都成为 $\alpha L$。照（22.3）用终点窗口夹逼，所得概率是该点的杀死热核对角元除以自由热核对角元 $1/\sqrt{2\pi}$，即
$$
 \frac{2\sqrt{2\pi}}{(a+b)\varepsilon}
  \sum_{j\ge1}\sin^2(j\pi\alpha)e^{-j^2\pi^2/(2(a+b)^2\varepsilon^2)}.
$$
最低频系数为 $\sin^2(\pi\alpha)>0$，故保留 $j=1$ 即为乘性首项，$\varepsilon^2$ 乘对数趋到 $-\pi^2/[2(a+b)^2]$。若 $a=b=1$，只剩奇数，便回到（22.2）。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

对任一 $V=W,G$，一致小球的 $\varepsilon^2$ 对数系数是 $-\pi^2/8$；平方积分范数的小球系数是 $-1/8$。因此 $\varepsilon^2\log\bigl[P(\|V\|_\infty\le\varepsilon)/P(\|V\|_2\le\varepsilon)\bigr]\to-(\pi^2-1)/8$。区间长度是一，逐路径 $\|V\|_2\le\|V\|_\infty$，所以分子事件包含于分母事件，对数应非正，与结果一致。用另一时间长度时需先相应地重算两把半径尺。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

（22.3）的核在 $y=\alpha\varepsilon$ 时，第一模态为 $\varepsilon^{-1}e^{-\pi^2/(8\varepsilon^2)}\cos(\pi\alpha/2)$。固定 $|\alpha|<1$ 保证系数非零，且 $p_1(0,\alpha\varepsilon)\to1/\sqrt{2\pi}$，故
$$
 P(\|G_t+\alpha\varepsilon t\|_\infty<\varepsilon)
 \sim \frac{\sqrt{2\pi}}\varepsilon\cos(\pi\alpha/2)\,e^{-\pi^2/(8\varepsilon^2)} .
$$
这里范数针对函数 $t\mapsto G_t+\alpha\varepsilon t$；若 $|\alpha|\ge1$，指定末端已不在开窗内，所以严格不越界的概率为零。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

条件密度在 $u\in(-1,1)$ 处为 $\varepsilon K_1^\varepsilon(0,\varepsilon u)/P_0(\tau_\varepsilon>1)$。提出首模态公共指数后，分子一致趋向 $\cos(\pi u/2)$，分母的对应首项趋于 $4/\pi$；余项由高频指数尾和在整个窗口一致控制。得到极限密度 $(\pi/4)\cos(\pi u/2)$，积分确为一。该密度在中心比均匀分布高，在两端为零，反映了存活路径的终点也避开了吸收墙。

</div>


## 第二十三章

[返回本章](23_gaussian_shifted_small_balls_and_cameron_martin_cost.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

正方向构成平面 $x_3=0$，故 $(2,-1,0)$ 的 Cameron–Martin 平方代价是 $4/4+1=2$，极限比为 $e^{-1}$。$(0,0,1/5)$ 离支撑平面恰为 $1/5$；由于用的是开球，$r\le1/5$ 就没有质量，极限为零。$r>1/5$ 时平面截面是半径 $\sqrt{r^2-1/25}$ 的圆盘，故概率又为正。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

每项 $h_j^2/\lambda_j=4^{-j}$，所以 $S_N=(1-4^{-N})/3$。$b_N$ 有 $N$ 个系数一，普通范数为 $\sqrt N$。取对数后（23.2）给
$$
 0\le\log R_r(h)+1/6\le4^{-N}/6+r\sqrt N .
$$
对小于 $1/4$ 的半径，取 $N=\lceil\log_4(1/r)\rceil$，第一项至多 $r/6$，第二项为 $O(r\sqrt{\log(1/r)})$。这只是用有限投影得到的误差上界，不必须等于真正的校正项。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

$k_j^2/\lambda_j=1/16$，所以 $S_N=N/16$。$b_N$ 的系数为 $2^{j-2}$，有
$$
 \|b_N\|^2=(4^{N+1}-4)/48\le4^N/12.
$$
因此 $\log R_r(k)\le-N/32+r\,2^N/\sqrt{12}$。取题定 $N$ 时 $r2^N\le1$，且 $N>\log_2(1/r)-1$，有 $R_r(k)\le e^{1/32+1/\sqrt{12}}r^{1/(32\log2)}$。证明只给一个有用的上界指数，没有相应下界，所以不能据此辨认精确幂指数。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

$\|h_j\|_C=1$，而 $\|h_j\|=\sqrt{\lambda_j}\to0$。固定 $r>0$，条件于除第一个正方差坐标之外的所有坐标后，$\|x\|=r$ 要求一个连续正态变量的平方等于常数，概率为零。现在 $h_j\to0$ 时，除在边界 $\|x\|=r$ 以外，$1_{\{\|x-h_j\|<r\}}\to1_{\{\|x\|<r\}}$，有界收敛给 $R_r(h_j)\to1$。但对每个固定 $j$，式（23.1）让 $r\downarrow0$ 得到 $e^{-1/2}$。所以对每一个半径，单位球上相应误差的上确界至少为 $1-e^{-1/2}$，不随半径一起消失。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

代入（23.4）得到 $R_r(h)\le e^{-(2r)^2/(2r^2)}=e^{-2}$。反过来当 $0<a\le1$ 且 $R_r(h)\ge a$，取对数有 $(\|Q_Nh\|-r)_+\le\sqrt{2\lambda_{N+1}\log(1/a)}$，所以
$$
 \|Q_N h\|\le r+\sqrt{2\lambda_{N+1}\log(1/a)} .
$$
零尾方差时，任何超过 $r$ 的尾长度使小球比为零，故同一个公式在根号项为零时也成立。例如正的概率比下限不允许中心保持固定的尾长度同时移入方差趋零的方向。

</div>

## 第二十四章

[返回本章](24_posterior_small_ball_modes_and_penalized_estimation.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$CL^*=(4,1,0,\ldots)^\top$，$S=4+1+1=6$，故 $m(y)=(2,1/2,0,\ldots)^\top$。头两维的后验协方差为
$$
 \begin{pmatrix}4&0\\0&1\end{pmatrix}
 -\tfrac16\begin{pmatrix}16&4\\4&1\end{pmatrix}
 =\begin{pmatrix}4/3&-2/3\\-2/3&5/6\end{pmatrix}.
$$
其余坐标从未进入观测，与头两维和观测噪声原本独立，所以保持中心零、原方差并与前两维的后验独立。即使先验头两维独立，知道它们的带噪和也会诱导负协方差。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

数据项只看 $h_1$，其余方向在最小化时皆置零，否则白白增加先验代价。令 $t=h_1^2\ge0$，需最小化 $\tfrac12(y-t)^2+t/(2\lambda_1)$。它严格凸，无约束极小点是 $t=y-1/(2\lambda_1)$，受约束时取其正部。若 $y\le1/(2\lambda_1)$，唯一中心为零；若 $y>1/(2\lambda_1)$，两个中心是 $\pm\sqrt{y-1/(2\lambda_1)}e_1$。门槛正好时 $t$ 仍只能为零。由定理 24.2，这不是两条候选曲线的简单排序，而确实是全部强小球众数。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

展开两项损失的差，在 $m=m(y)$ 与方向 $v$ 处，线性项是
$$
 \langle m,v\rangle_C+\tau^{-2}\langle Lm-y,Lv\rangle .
$$
由例题里的正规方程（或代入 $m=CL^*S^{-1}y$ 与 $Lm-y=-\tau^2S^{-1}y$）此和为零。因此
$$
 J(m+v)-J(m)=\tfrac12\|v\|_C^2+\tfrac1{2\tau^2}\|Lv\|^2 .
$$
若 $Lv=0$，仍有先验代价；观测有响应时还要加上该响应平方。这也直接证明同半径的后验概率比趋于这个代价差的负指数。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

在中心高斯律下，无穷多个正方向的标准化坐标 $X_j/\sqrt{\lambda_j}$ 独立标准正态，平方具有均值一。由大数律，其平方部分和增长到无穷，所以 $\mu(\mathcal H_C)=0$。后验密度处处严格正且有限，故 $\nu\sim\mu$，也有 $\nu(\mathcal H_C)=0$。但有限的 $J$ 只在 $\mathcal H_C$ 取得，定理 24.2 给全部强众数都在其中。若 $h\in M\setminus\mathcal H_C$，引理 23.1 仍给 $\mu(B(h,r))>0$（任意 $r>0$），因此后验球也正。只是（24.2）的标准化概率趋零，远不及众数球，并非附近没有样本。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

损失依赖 $h_1^2$，原高斯律自反对称，因此后验也自反对称。后验的二阶矩有限，因为其对先验密度比有统一上界，故均值存在且是零。由练习 24.2 两个强众数是 $\pm\sqrt2\,e_1$。零点代价 $J(0)=9/2$；两处众数的损失为 $1/2$、先验代价为 $2$，总计 $5/2$。所以零球除以任一个众数球的概率比趋 $e^{5/2-9/2}=e^{-2}$。均值在两侧之间，不表示居中的可行曲线有最高的小球质量。

</div>


## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

代入例题 25.4 的矩阵，新前两维协方差为

$$
 \begin{pmatrix}2&1/2\\1/2&1/2\end{pmatrix}.
$$

唯一非平凡相对方差比为 $\rho=3$，方向白化标量 $Z(u;x)=(\langle x,e_1\rangle+2\langle x,e_2\rangle)/\sqrt2$。由（25.4），密度比为 $3^{-1/2}\exp[Z(u;x)^2/3]$。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

将 $\rho=4$ 代入（25.6）和（25.7），得到

$$
 D_{\rm KL}(Q\|P)=\tfrac12(3-\log4),\qquad
 D_{\rm KL}(P\|Q)=\tfrac12(-3/4+\log4),\qquad
 h(P,Q)=\sqrt{4/5}.
$$

两种相对熵不同，亲和度则对两者的互换保持对称。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

相对方差比为二和二分之一，取逆后仅互换两者。并且 $\log2+\log(1/2)=0$。由（25.6），$D_{\rm KL}(Q\|P)=\frac12[(2-1)+(1/2-1)]=1/4$。反向公式的方差比取逆后给完全相同的和，因此也为 $1/4$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

对有限截断方向 $u^{(m)}=\sum_{i\le m}\langle u,e_i\rangle e_i$，式（25.2）的 $P$ 方差为 $\sum_{i\le m}\langle u,e_i\rangle^2=\|u^{(m)}\|^2$。平方均值收敛保证方差趋于 $\|u\|^2$，证明所述公式。若 $H$ 无限维，正交基上的白化坐标在 $P$ 下是独立标准正态，由大数律，平方的样本平均趋向一，故平方和几乎必然无穷大。以这些坐标构造的整个标准化序列一般不属于 $H$，但每个固定方向都仍有合法的标量极限。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

相对算子允许半正定，命题 25.1 的截断坐标构造和协方差式仍成立，因为其证明只需要相对算子有界和非负。设相对单位方向 $u$ 在 $Q$ 下方差为零，则 $Z(u)=0$ 在 $Q$ 下几乎必然。在 $P$ 下该坐标是标准正态，所以 $P(Z(u)=0)=0$。共同 Borel 版本使事件 $\{x:Z(u;x)=0\}$ 可测，它在一律下概率一而在另一律下概率零，正是互相奇异的证据。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$\rho_j-1=j^{-3/4}$，平方和 $\sum_j j^{-3/2}$ 有限，故由（26.2）两律等价。但该相对扰动是正算子，其迹类判据是特征值之和有限，而 $\sum_jj^{-3/4}$ 发散。因此 $K$ 为 Hilbert–Schmidt 算子但非迹类。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

所有 $\rho_j$ 都在 $[1/2,1)$ 内，所以 $S$ 有统一正下界 $1/2$ 和上界一；$\rho_j-1\to0$，相对对角扰动紧。然而

$$
 \sum_j(\rho_j-1)^2=\frac14\sum_j j^{-1}=\infty.
$$

定理 26.2 因此给两律奇异。这表明所有相对方差均正且趋近一，尚不足以保证无穷维等价。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

在（26.3）中，随机中心化部分为 $\frac12\sum_j\alpha_j(Z_j^2-1)$。各坐标独立且 $\operatorname{Var}_P(Z_j^2)=2$，所以全部随机级数的方差是 $\frac12\sum_j\alpha_j^2<\infty$。保留第 $m$ 项之后的尾部，其方差正是

$$
 \frac12\sum_{j>m}(1-\rho_j^{-1})^2.
$$

由平方可和性，该尾部方差趋零，故随机级数的平方均值收敛也可直接这样核对。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

对小的非负 $h$，$h-\log(1+h)=\int_0^h t/(1+t)\,dt\le h^2/2$。取 $h=j^{-\gamma}$，由（26.4）可得尾和

$$
 0\le\frac12\sum_{j>m}(\rho_j-1-\log\rho_j)
 \le\frac14\sum_{j>m}j^{-2\gamma}
 \le\frac{m^{1-2\gamma}}{4(2\gamma-1)} .
$$

最后一步用下降正函数的积分比较，要求 $2\gamma>1$。这不仅证明有限，也给出截断误差量级。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

在旋转方向 $u_{2j-1}=(e_{2j-1}+e_{2j})/\sqrt2$，白化坐标为

$$
 Z_{2j-1}(x)=\frac{(2j-1)\langle x,e_{2j-1}\rangle+
                       2j\langle x,e_{2j}\rangle}{\sqrt2}.
$$

其相对方差为 $1+1/j$，所以对应对数密度贡献为

$$
 \frac12\left[\frac{Z_{2j-1}(x)^2-1}{j+1}
        +\frac1{j+1}-\log(1+1/j)\right].
$$

中心化独立波动具有可求和方差，而确定差值为 $O(j^{-2})$。若把所有未中心化随机平方项与所有对数方差项分别相加，确定正级数 $\sum_j\log(1+1/j)$ 已发散；随机非负级数 $\sum_j Z_{2j-1}^2/(j+1)$ 也几乎必然发散，因为它与发散调和级数 $\sum_j1/(j+1)$ 的差正是已收敛的中心化级数。因此必须按本章的方式作中心化配对。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

一维下 $B=\sigma\tau$、$T=\tau/\sigma$，故
$W_2^2=(m-n)^2+\sigma^2+\tau^2-2\sigma\tau=(m-n)^2+(\sigma-\tau)^2$。取同一个 $Z\sim N(0,1)$，令 $X=m+\sigma Z,Y=n+\tau Z$，或写成 $Y=n+(\tau/\sigma)(X-m)$，便达到这个值。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

公共坐标上分别按标准差比例缩放，故 $T=\operatorname{diag}(3,1/2)$。最小平方成本是 $(1-3)^2+(2-1)^2=5$。也可算 $C^{1/2}DC^{1/2}=\operatorname{diag}(9,4)$，故 $\operatorname{tr}B=3+2$，代入（27.4）同样得 $5+10-2(5)=5$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$C^{1/2}DC^{1/2}=\begin{pmatrix}2&2\\2&8\end{pmatrix}$，迹为 10、行列式为 12；若其特征值为 $\lambda_1,\lambda_2$，则 $\sqrt{\lambda_1}+\sqrt{\lambda_2}=\sqrt{10+2\sqrt{12}}$。所以平方成本为 $9-2\sqrt{10+4\sqrt3}$。直接共用 $Z$ 的映射是 $D^{1/2}C^{-1/2}$；因 $D^{1/2}$ 的两个非对角元同为 $(\sqrt3-1)/2\ne0$，乘 $\operatorname{diag}(1,1/2)$ 后两非对角元不等。这不可能等于最优的对称 $T$，故共用 $Z$ 的这一配对不是最优。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

取实函数 $g(x)=\min(1,||x|-1|)$，它是 1-Lipschitz。对两点律，$g$ 恒为零；对标准正态，$g>0$ 几乎必然，故其均值严格正。任何配对都满足 $\mathbb E g(Y)\le\mathbb E|Y-X|\le(\mathbb E|Y-X|^2)^{1/2}$，所以最小平方成本也严格正。相同方差只使协方差下界等于零，并不保证一般边缘可由恒等映射相互搬到。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

$C^{1/2}DC^{1/2}=bC^2$，其正定平方根是 $\sqrt b\,C$，所以 $T=\sqrt b\,I$。以 $Y=n+\sqrt b(X-m)$ 配对，得 $\mathbb E\|X-Y\|^2=\|m-n\|^2+(\sqrt b-1)^2\operatorname{tr}C$。在（27.4）中 $\operatorname{tr}D=b\operatorname{tr}C$、$\operatorname{tr}B=\sqrt b\,\operatorname{tr}C$，得到完全相同的数。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

由（28.1），$W_2^2=\sum_{j\ge1}(2^{-j}-3^{-j})^2$。三项都是等比级数，分别为 $\sum4^{-j}=1/3$、$\sum9^{-j}=1/8$ 及 $2\sum6^{-j}=2/5$，故所得为 $1/3+1/8-2/5=7/120$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

令 $X=m+\sum_j\sqrt{c_j}Z_je_j$、$Y=n+2\sum_j\sqrt{c_j}Z_je_j$，共用独立的标准正态 $Z_j$。两端均值、协方差正确，平方差期望为 $\|m-n\|^2+\sum_jc_j$，因为中心随机差的均值零、二阶矩是这份迹。各坐标都使 Cauchy–Schwarz 的协方差上界取等，故配对最优。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

函数 $x^{-2}$ 递减，故
$$
 \int_{N+1}^\infty x^{-2}\,dx\le\sum_{j>N}j^{-2}
 \le\int_N^\infty x^{-2}\,dx
$$
对 $N\ge1$ 成立，即平方距离在 $1/(N+1)$ 与 $1/N$ 之间。每个有限 $N$ 下原律的第 $N+1$ 坐标都有正方差，而截断律该坐标恒为零，故所有有限 $N$ 下都奇异。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

记 $R_N(x)=N^{-1}\sum_{j=1}^N\langle x,e_j\rangle^2/c_j$，则
$$
 A=\bigcap_{r\ge1}\ \bigcup_{N_0\ge1}\ \bigcap_{N\ge N_0}
       \{x:|R_N(x)-1|<1/r\}.
$$
各有限坐标和连续，故此集合可测。原律按强大数律令 $R_N\to1$，尺度 $b$ 律则令 $R_N\to b$；只要 $b\ne1$，同一事件就分别有概率 1 与 0。事件的定义本身无须提前知道 $b$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

任一配对给 $|\mathbb E f(X)-\mathbb E f(Y)|\le L\,\mathbb E\|X-Y\|\le L(\mathbb E\|X-Y\|^2)^{1/2}$。对所有配对取下确界即可；有限二阶矩保证 $f$ 可积。若取 28.3 节的有界可测函数 $f=1_A$，原律和每个 $b\ne1$ 的期望相差 1，但当 $b\to1$ 时 $W_2$ 趋零。因此即便把有界函数统一限制为 $|f|\le1$，也没有依赖于这个上界的固定常数可以替代 Lipschitz 常数。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$\sum_j1/j^2$ 有限，所以前者由 Doob 尾控制得到 $\ell^2$ 值连续过程。$\sum_j1/j$ 发散，尽管坐标方差逐个趋零，固定正时刻的平方和仍几乎必然发散。趋零只控制坐标单项，不控制所有方向的能量总和。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

由独立性，方差为 $t\sum_{j\ge1} j^{-2}=t\pi^2/6$。删去的部分是独立于前 $N$ 项的尾和，它的方差为 $t\sum_{j>N}j^{-2}\le t/N$。这里 $f$ 的平方可和系数使一个给定方向的读数合法，并没有构造出一个 $\ell^2$ 状态。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

展开两个内积，异坐标因独立和中心性没有交叉项。同一个坐标的双时协方差为 $\lambda_j\min(s,t)$，求和得到 $\min(s,t)\langle Qf,g\rangle$。原 Hilbert 内积正交不保证 $Q$ 加权后仍正交；例如 $Qe_1=e_1,Qe_2=2e_2$，$f=e_1+e_2,g=e_1-e_2$ 正交，却有 $\langle Qf,g\rangle=-1$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

独立性给 $\mathbb E e^{-\sum_{j=1}^N\beta_j(t)^2}=(1+2t)^{-N/2}$。当 $t>0$，该值趋于零。由有界收敛，若无限平方和为有限数，负指数严格为正；期望为零只允许平方和无穷几乎必然。这与每个 $\ell^2$ 向量有有限平方范数矛盾。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

对部分尾和使用 Doob 最大不等式，上界为 $4T\sum_{j>N}2^{-j}=4T\,2^{-N}$。在 $L^2(C([0,T];H))$ 中让部分和的上端趋于无穷，上界保留，所以也是整个尾过程一致范数平方的期望上界。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

一维的 $\lambda_j=\pi^2j^2$。平稳方差逐项求和得到 $\mathbb E\|X\|_{L^2}^2=\sum_j(2\pi^2j^2)^{-1}=(2\pi^2)^{-1}(\pi^2/6)=1/12$。正因为这列方差可和，在这里才有平方可积空间中的平稳律。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

$d=2$ 需要 $s>0$；$d=3$ 需要 $s>1/2$。在两种等号情况下，第 $m$ 层的总方差都与 $m^{-1}$ 同阶，调和和式发散。由于各模态独立高斯，这也排除了在门槛空间中用另一个随机向量实现同一坐标律的可能。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

$s+1-d/2=1/4$，所以 $0<1/8<1/4$，条件满足。Kolmogorov 的时间指数需 $m\eta>1$，即 $m>8$，最小整数是 9；对应使用第 18 阶的高斯范数矩。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

利用 $X_k(t+h)=e^{-\lambda_k h}X_k(t)+$ 独立新增噪声，零初值下协方差为 $e^{-\lambda_k h}(1-e^{-2\lambda_k t})/(2\lambda_k)$。平稳时 $\operatorname{Var}(X_k(t))=1/(2\lambda_k)$，协方差改成 $e^{-\lambda_k h}/(2\lambda_k)$，只取决于时间差。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

令 $\xi_k$ 独立标准正态，取时间 $t$ 的坐标为 $\sqrt{1-e^{-2\lambda_k t}}\xi_k/\sqrt{2\lambda_k}$，平稳坐标为 $\xi_k/\sqrt{2\lambda_k}$。这是两个固定时刻分布的一种耦合。由 $1-\sqrt{1-a}\le a$ 对 $0\le a\le1$ 成立，平方平均差不超过
$e^{-4\lambda_{\min}t}\sum_k(1+\lambda_k)^{-s}/(2\lambda_k)$，该和在门槛上方有限。这份耦合用同一组静态标准正态构造两个边际，并不主张随 $t$ 变化时的联合协方差也与同一条布朗热卷积相等。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$1+\sum_{j=0}^{m-1}2^j=2^m$，与这些区间指示函数的数目相同。所有 Haar 项都在该阶梯空间，且正交非零，所以正好构成基。若 $s,t$ 是网格点，则 $1_{[0,s]},1_{[0,t]}$（忽略端点）属于空间，于有限基上应用 Parseval 即得 $\operatorname{Cov}(B_m(s),B_m(t))=\min(s,t)$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

记中点为 $r$，标准系数为
$$
 Z=\frac{2B(r)-B(a)-B(b)}{\sqrt{b-a}}.
$$
其分子是前、后半段两个独立等方差高斯增量之差。两增量之和给端点差，与该差协方差为零，故独立。区间外的观测可由区间前的路径、区间后的增量及端点差生成；前、后增量集合和区间里面的增量独立，差系数又与端点差独立，所以同时与这些外部观测独立。由连续性可把有限多个外部点的结论扩展到整个外部路径。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

第 0 层帐篷在 $1/4,3/4$ 都是 $1/4$，第 1 层两点分别为各自帐篷的峰值 $1/(2\sqrt2)$。所以
$$
 B(1/4)=\tfrac14 Z_{-1}+\tfrac14 Z_{0,0}+\tfrac1{2\sqrt2} Z_{1,0},\qquad
 B(3/4)=\tfrac34 Z_{-1}+\tfrac14 Z_{0,0}+\tfrac1{2\sqrt2} Z_{1,1}.
$$
共享的只有前两项，协方差是 $3/16+1/16=1/4$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

取 $u=\sqrt{2\log(2N/\alpha)}$，由 $P(\max|Z|>u)\le2N e^{-u^2/2}$ 即可。振幅上界为 $2^{-j/2-1}\sqrt{2\log(2^{j+1}/\alpha)}$。单个中点修正的标准差只是 $2^{-j/2-1}$；同时约束的阈值额外含 $\sqrt{\log N}$ 的量级。这里只证明了一个足够阈值，不是精确分位数。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

$\operatorname{Cov}(\beta(t),B(1))=t-t=0$，由联合高斯知路径与端点独立；有限维独立可延伸至连续路径。展开两乘积得 $\operatorname{Cov}(\beta(s),\beta(t))=\min(s,t)-st$。在（31.2）中所有帐篷在 $1$ 处为零，故 $B(1)=Z_{-1}$，删掉直线项正好得到 $\beta$。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

一段未缩放残差等于 $\sqrt h$ 倍标准桥，给定网格值不改变它的律。正侧超过 $\varepsilon>0$ 的概率是 $e^{-2\varepsilon^2/h}$。两段桥条件独立，故两段都不过阈值的概率是 $(1-e^{-2\varepsilon^2/h_1})(1-e^{-2\varepsilon^2/h_2})$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

若两点在同一段 $[a,a+h]$，把 $u=(s-a)/h,v=(t-a)/h$ 代入桥的协方差，未缩放结果为 $h(u-uv)=(s-a)(a+h-t)/h$。若属于不同段，由独立性得零；若恰为网格点，残差确定为零，亦相容。中点 $u=v=1/2$，方差为 $h/4$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

由最长一段的正侧超过即是风险事件的一部分，下界为 $\exp(-2\varepsilon^2/h_*)$。对各段取并集，上界是 $\min\{1,\sum_i2\exp(-2\varepsilon^2/h_i)\}$，也可粗略写成 $\min\{1,2n\exp(-2\varepsilon^2/h_*)\}$。平均步长恒为 $1/n$，不防止某一大段长度仍接近一；此时最长段的正侧风险可保持为常数量级。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

标准 Gumbel 的 $1-\alpha$ 分位数为 $z_\alpha=-\log[-\log(1-\alpha)]$，代回给 $u_n=\sqrt{(\log(2n)+z_\alpha)/(2n)}$（充分大的 $n$）。有限样本用 $P(E_n>u)\le2n e^{-2nu^2}$，因此 $\sqrt{\log(2n/\alpha)/(2n)}$ 具有至少 $1-\alpha$ 的覆盖率；这条上界可能偏保守，但不依赖渐近近似。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

由间隙桥独立及中点方差，$Q_n$ 分布等于 $\max_{i\le n}|Z_i|/(2\sqrt n)$，其中 $Z_i$ 独立标准正态。高于 $(1+\delta)\log n/(2n)$ 的平方阈值，概率不超过 $2n^{-\delta}$。低于平方阈值 $(1-\delta)\log n/(2n)$ 要求所有 $|Z_i|$ 不超过 $x=\sqrt{2(1-\delta)\log n}$。在区间 $[x,x+1/x]$ 上积分正态密度，最小密度乘长度至少 $c x^{-1}e^{-x^2/2}$，其中 $x\ge1$ 可固定 $c>0$。因此低阈值概率至多 $\exp[-c'n^\delta/\sqrt{\log n}]$，趋于零；再让 $\delta$ 任意小即得结论。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

$p=q=2$ 的三个系数为 $1,4,2$，在同一单位坐标缩并后有 $H_2^2=H_4+4H_2+2$。也可代入 $H_2(x)=x^2-1,\ H_4(x)=x^4-6x^2+3$，右侧恰为 $x^4-2x^2+1$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

单个 $G^2-1$ 的方差为 2，第四矩为 $105-4\cdot15+6\cdot3-4+1=60$，所以第四累积量为 $60-3\cdot2^2=48$。独立性使方差和第四累积量可加，得 $V=2\sum_j\lambda_j^2$、$EF^4-3V^2=48\sum_j\lambda_j^4$。相应 $f=\sum_j\lambda_j e_j\otimes e_j$ 有 $f\otimes_1f=\sum_j\lambda_j^2 e_j\otimes e_j$，已经对称；在（33.2）中两个系数是 16 和 32，相加得到 48。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

三个非零阶项和常数项给 $H_3^2=H_6+9H_4+18H_2+6$。平方取期望为 $6!+81\cdot4!+324\cdot2!+36=3348$。因为方差为 $3!=6$，第四矩差是 $3240$。在（33.2）里各缩并范数都为 1，第一行给 $36(9+9)=648$，第二行给 $81\cdot4!+324\cdot2!=2592$，恰合 $3240$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

设缩并坐标为 $j$，自由指标分别为 $a,b$。一个输出系数写为 $\sum_j f_{a,j}g_{b,j}$，其平方不超过 $(\sum_j f_{a,j}^2)(\sum_j g_{b,j}^2)$。对 $a,b$ 求和即得所述范数界。对称化是若干坐标等距变换的平均，取范数后用三角不等式，不会增加范数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

$\|f_m\|^2=1/2$，故由等距关系 $E I_2(f_m)^2=1$。缩并后 $f_m\otimes_1f_m=(2m)^{-1}\sum_i e_i\otimes e_i$，平方范数为 $1/(4m)$，已经对称。由（33.2）或第 2 题得第四矩为 $3+12/m$，趋于 3。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

梯度恒为 $u$，所以 $\Gamma=\|u\|^2=1$，Stein 误差直接为零，不需随样本量取任何极限。$W(u)$ 本身就是由等距高斯线性映射给出的标准正态；四阶差与梯度的方差都为零。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

当 $q=2$ 时，$F^2$ 只可能有 0、2、4 阶，$\Gamma-1=\tfrac12 J_2(F^2)$；故 $\kappa=3\cdot\tfrac12\|J_2(F^2)\|_2^2$，而其方差是 $\tfrac14\|J_2(F^2)\|_2^2$，两者之比为 $1/6$。独立平方和例子中 $\Gamma=m^{-1}\sum G_i^2$ 的方差为 $2/m$，正等于 $(12/m)/6$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

先将 $F$ 除以 $\sqrt V$，应用（34.2），上界变为
$2\sqrt{\frac{q-1}{3q}(EF^4-3V^2)/V^2}$。
同乘正数是实轴上的 Borel 双射，原空间的每个测试集与缩放后的测试集一一对应，故概率差上确界不变。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

由第 33 章有 $EF_m^4-3=48\sum_j\lambda_{mj}^4$。此和至少为 $\max_j|\lambda_{mj}|^4$，至多为 $(\max_j|\lambda_{mj}|^2)\sum_j\lambda_{mj}^2=\max_j|\lambda_{mj}|^2/2$。所以它趋零恰等价于最大系数趋零；由定阶四阶矩定理得到结论。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

不同 Hermite 阶正交，故 $\operatorname{Var}(U_a)=1$。在 $a=0$ 时第四矩为 3，导数是 $-4E[G^3H_3(G)]=-4(15-3\cdot3)=-24$；归一化因子对该导数无一阶影响。故小的正 $a$ 让第四矩低于 3。另一方面当 $a\to\infty$ 时第四矩趋于 $EH_3(G)^4/36>3$，由连续性存在题述正根。对于任何 $a>0$，$U_a$ 是有非零三次项的高斯多项式，在一侧尾部三次项压过高斯密度的二次指数，故其正参数矩母函数发散，而正态的矩母函数处处有限。这说明不能把定理扩成任意混合阶的多项式。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$W_1$ 是两个独立边权之和，均值为一。$\mathbb EA^2=e^{\gamma^2}/4$，故方差 $2(e^{\gamma^2}/4-1/4)=(e^{\gamma^2}-1)/2$。$\gamma=0$ 时各边恒为 $1/2$、每柱质量为其长度，逐层及极限的推前测度都为均匀 Lebesgue 概率。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

以二为底的指数为 $(p-1)(-1+3p/4)$，故 $b(5/4)=2^{-1/64}$、$b(2)=2^{1/2}$。前一个严格小于一，使该阶增量范数能求和并保住均值；第二个超过一，不能用这一层质量平方的收缩系数获得同一个结论。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

以二为底的指数 $(p-1)(-1+3p/2)$ 在 $p=3/4$ 时等于 $-1/32$。对 $0<p<1$，和的 $p$ 次幂不超过各项的 $p$ 次幂之和，取期望得 $\mathbb E W_n^{3/4}\le2^{-n/32}$。$W_n$ 几乎必然收敛，而 Fatou 给其极限三分之四阶矩为零，所以极限为零。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

柱质量是 $M_uW^{(u)}$，两部分独立，其均值是 $(1/2)^n\cdot1=2^{-n}$。固定路径的柱逐层降到单点，极限单点质量不超过每一级的柱质量，故其期望不超过所有 $2^{-n}$，只能为零。一个二进端点在路径空间最多有两条表示，所以推前后也无质量。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

路径上的第一条边有 $N(\gamma,1)$ 律，所求概率为 $\Phi(\gamma)$；旁边一条在给定路径后仍是标准正态，概率 $1/2$，其中 $\Phi$ 是标准正态分布函数。忘掉路径等于将「左边偏移」与「右边偏移」的两种联合律等权混合，不是把两个独立的、同样偏移的正态并排放置。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

局部维数为 $1-(\tfrac12\log2)/(2\log2)=3/4$。$a=2^{-1/2}$，故 $2^s a<1$ 要求 $s<1/2$，临界时平均能量已无穷。二阶矩是 $1/[2(1-2^{-1/2})]=1/(2-\sqrt2)$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

每个 $k$ 的概率是把 $(1-a)m_2^\star a^k$ 除以总质量 $m_2^\star$，即 $(1-a)a^k$，共前缀长度均值为 $a/(1-a)$。这个联合概率先用 $W^2$ 对环境加权，之后才在同一环境按 $\mu/W$ 独立抽两个点；原环境律不带前一个加权因子。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

上尾为 $\mathbb E[W\mathbf1_{\{W>e^{0.2n}\}}]$，至多 $e^{-0.05n}\mathbb EW^{5/4}$；下尾至多 $e^{-0.2n}\mathbb E[\mathbf1_{\{W<e^{-0.2n}\}}]\le e^{-0.2n}$。两列均可求和，不用沿路径各层的子极限相互独立。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

按质量联合律中 $x$ 的位置边际均匀，薄带概率至多 $2^{m_n+1-n}\le2n^{-C}$。所以可用 $C>1$；此时 $m_n/n\to1$，同样可把球的维数夹到柱的维数。$C=1$ 时这条求和估计不够，不能由它判定无限次是否命中。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

独立公平路径所经过的边仍是独立标准正态，所以前缀对数乘积每层均值为 $-\log2-\gamma^2/2$，强大数律给同一极限。按质量取样时每项正态平均移到 $\gamma$，极限成 $-\log2+\gamma^2/2$。前缀乘积不是柱的极限质量，后者还乘上一个随层变化的子极限；原联合律下若要推到极限测度，要单独控制那个因子。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

$\mathbb E X=\sum_{j\ge1}2^{-j}=1$；独立正态平方的方差为二，故 $\operatorname{Var}(X)=2\sum_{j\ge1}4^{-j}=2/3$。逐项求导 $\psi'(t)=\sum_j 2^{-j}/(1+2t2^{-j})$ 由支配收敛在 $t\downarrow0$ 时趋于一。命题37.1给 $t^2v_t\le t\mu_t$，除以 $t^2$ 即得不等式。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

$b=2,c=1$，有 $A=\pi/\sqrt2$、$D=(A/2)^2=\pi^2/8$。乘四相当于把高斯向量放大两倍，故 $\mathbb P(\|2G\|\le\varepsilon)=\mathbb P(\|G\|\le\varepsilon/2)$，其负对数首项是 $4D\varepsilon^{-2}=\pi^2/(2\varepsilon^2)$。直接换成 $c=4$ 后 $A$ 乘二、$D$ 乘四，恰与缩放一致。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

此时 $A=\pi(2c)^{1/4}/[2\sin(\pi/4)]$，$D=3(A/4)^{4/3}$。所求为 $-\log\mathbb P(\|G\|\le\varepsilon)\sim D\varepsilon^{-2/3}$，等价地 $-\log\mathbb P(X\le x)\sim D x^{-1/3}$。二者由 $x=\varepsilon^2$ 联系。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

设只在有限集合 $J_0$ 中用 $\lambda'_j>0$ 替换原 $\lambda_j>0$，则
$$
\widetilde\psi(t)-\psi(t)
=\tfrac12\sum_{j\in J_0}\log\frac{1+2t\lambda'_j}{1+2t\lambda_j}
\longrightarrow \tfrac12\sum_{j\in J_0}\log(\lambda'_j/\lambda_j).
$$
这里 $\widetilde\psi$ 表示新谱的 Laplace 指数。这个差为 $O(1)$，故不改变发散到无穷的幂律 Laplace 指数的首项。小球概率本身之比的极限还涉及更精细的反向推断，不能只把对数首项代入指数而得到。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

$v_t/\mu_t^2\le1/(t\mu_t)$，而 $t\mu_t\sim A\alpha t^\alpha$，故界为 $O(t^{-\alpha})$。若 $\mu_t$ 与 $x$ 同阶且 $t\to\infty$，则 $t^{\alpha-1}\asymp x$，所以 $t\asymp x^{-1/(1-\alpha)}$，相对方差为 $O(x^{\alpha/(1-\alpha)})=O(x^{1/(b-1)})$。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$r=1$、$b=-\log a>0$，定理给负对数首项 $[\log(1/\varepsilon)]^2/(-\log a)$。当 $a=e^{-2}$ 时，$C=1/(4b)=1/8$；故 $-\log\mathbb P(X\le x)\sim\tfrac18[\log(1/x)]^2$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$-\log\lambda_j\sim3j^2$， $r=2,b=3$，故 $C=1/(3\sqrt3)$、$\gamma=3/2$。于是 $\psi(t)\sim(\log t)^{3/2}/(3\sqrt3)$，小球负对数首项是 $[2\log(1/\varepsilon)]^{3/2}/(3\sqrt3)$。系数四只在 $-\log\lambda_j$ 中贡献一个有界偏移，不改变与 $3j^2$ 的等价关系，不能影响此级首项。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

$\log t=s+k\log s\sim s$，故引理给 $\psi(t)\sim Cs^\gamma$。又
$$
\mu_t/x=O((\log t)^{1/r}/s^k)=O(s^{1/r-k})\to0.
$$
因此 $\mathbb P_t(X\le x)\to1$，恢复原律时同样有 $\mathbb P(X\le x)\ge e^{-\psi(t)}\mathbb P_t(X\le x)$，给出负对数在 $s^\gamma$ 尺度的上界 $C$。另一方向仍取 $t=1/x$。无需把 $k$ 固定在定理中的具体值。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$d=2$，协方差特征值为一、四，故 $\prod_j\sqrt{\lambda_j}=2$，而 $\Gamma(2)=1$。命题38.3给 $\mathbb P(\|G\|\le\varepsilon)\sim\varepsilon^2/4$；取负对数再除以 $\log(1/\varepsilon)$ 便得到极限二。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

任选整数 $d>k$。无穷级数的小球包含于前 $d$ 项的同半径小球事件，故其概率至多为 $O(\varepsilon^d)=o(\varepsilon^k)$，其中隐含常数可依赖于所取的 $d$ 和特征值。这并不与 $\mathbb E\|G-G_d\|^2=\sum_{j>d}\lambda_j\to0$ 冲突，后者是在 $d\to\infty$ 时控制平均平方误差，前者是在固定 $d$（任选充分大）下令 $\varepsilon\downarrow0$；无法无条件交换这两个极限。

</div>
