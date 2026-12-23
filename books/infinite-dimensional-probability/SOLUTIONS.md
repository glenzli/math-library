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
