# 第十六章　复射影空间的 K 环：一条线丛产生所有次数

在复射影空间里，线丛的虚差平方以后远未归零；它的幂逐层记录新的偶维胞腔。胞腔的长正合列先告诉我们每一层多出一个整数，却没有告诉我们这条线丛的幂究竟生成整个整数格，还是只生成某个有限指数的子群。为排除这个差别，需要拿新幂的首个非零 Chern 特征标与球面生成元逐项对照。这样一来，有理公式就用于确定一个整数倍，而不是把整个问题偷偷改成有理系数。

## 16.1　输入的 Bott 形式与球面归一

### 锥的哪个部分给出连接箭头

沿用[第五章](05_split_reduced_k_functoriality.md)的 $X/A=X_+/A_+$。以下 $(X,A)$ 是有限 CW 对，即 $A$ 是 $X$ 的子复形。对带基点的有限 CW 复形 $Z$，记 $\Sigma Z=S^1\wedge Z$ 为约化悬挂，约定 $\Sigma^0 Z=Z$。用非负整数 $r$ 定义
$$
\widetilde K^{-r}(Z)=\widetilde K^0(\Sigma^r Z),\qquad
K^{-r}(X,A)=\widetilde K^{-r}(X/A),\qquad
K^{-r}(X)=\widetilde K^{-r}(X_+).
$$
在 $r=0$ 时，这和第五章的绝对群、相对群一致。

对带基点的空间 $V$，记 $CV$ 为约化锥，即在 $V\times[0,1]$ 中将 $V\times\{1\}$ 和基点线一起缩成一点。锥的底为 $V\times\{0\}$。沿包含 $i_+:A_+\to X_+$ 把 $CA_+$ 的底粘在 $X_+$，得 $C=X_+\cup_{i_+}CA_+$。分别将 $CA_+$ 或 $X_+$ 压成一点，得到
$$
C\xrightarrow{r}C/CA_+=X/A,\qquad
C\xrightarrow{p}C/X_+=\Sigma A_+ .
$$
第一种是带基点同伦等价。所用的一般事实是，塌缩可在自身内保基点收缩的子复形给出同伦等价。由 CW 对的同伦延拓性质，将该子复形的收缩延成全空间上从恒等出发的同伦。末端经过商，给出一个从商返回全空间的映射。原同伦与商映射复合后沿商下降，就分别验证两种复合都同伦于恒等。CW 对的同伦延拓性质可见[《代数拓扑与同伦论》命题 4.3](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/algebraic-topology/04_cw_complexes_and_cofibrations.md#42-圆盘上的同伦延拓)。于是连接由带基点同伦类 $c=p\circ r^{-1}:X/A\to\Sigma A_+$ 给出。这里 $r^{-1}$ 指同伦逆；$c$ 在带基点同伦范畴中自然，因为 $r,p$ 都是自然商映射。

第五章命题 5.9 分别用于 $(X_+,A_+)$、$(C,X_+)$。第一对给出在 $\widetilde K^0(X_+)$ 处的正合。第二对给出在 $\widetilde K^0(C)$ 处的正合，经 $r^*$ 识别就是在 $\widetilde K^0(X/A)$ 处的正合，且进入该项的箭头为 $c^*$。这里使用[第十二章](12_bundle_homotopy_and_circle_clutching.md)的同伦不变性。

还要检查 $\widetilde K^0(\Sigma A_+)$ 处。对包含 $X_+\subset C$ 再做一次锥，得 $J=C\cup_{X_+}CX_+$。塌缩 $CX_+$ 得同伦等价 $r':J\to\Sigma A_+$，塌缩 $C$ 得商映射 $b:J\to\Sigma X_+$。把 $\Sigma A_+$ 的参数区间分为两半。第一半沿 $i_+$ 从 $CX_+$ 的锥尖走到底，第二半从 $CA_+$ 的底走到锥尖，两半在公共底上相接，给出映射 $s:\Sigma A_+\to J$。经过 $r'$ 后，第一半被压成基点、第二半照原方向走完悬挂。重新调节参数可见 $r's$ 同伦于恒等，所以 $s$ 为同伦逆。经过 $b$ 后，第二半被压成基点，第一半沿 $i_+$ 逆走悬挂，故 $bs$ 同伦于 $\Sigma i_+$ 后接悬挂参数反射。反射是同胚，所诱导同态为自同构，故这两个悬挂映射诱导的拉回有相同的像。将命题 5.9 用于 $(J,C)$，并用 $r'|_C=p$，就得到 $c^*$ 的核等于 $(\Sigma i_+)^*$ 的像。

将这三个空间对同时悬挂任意次，包含仍是子复形包含，商与悬挂交换。逐次应用相对零次的正合，便得到由
$$
A_+\xrightarrow{i_+}X_+\xrightarrow{q}X/A\xrightarrow{c}
\Sigma A_+\xrightarrow{\Sigma i_+}\Sigma X_+\longrightarrow\cdots
$$
反向拉回形成的负次数正合列。若空间对已经带基点且 $A$ 含基点，在以上构造中以 $A,X$ 代替 $A_+,X_+$，就得到绝对项也约化的版本。

### Bott 乘积把负次数接成一圈

取 $\beta=1-[\gamma_1]$，其中 $\gamma_1$ 是 $\mathbf{CP}^1\simeq S^2$ 上的重言线丛。[第十三章](13_complex_sphere_clutching_and_k_ring.md)的绕数计算说明 $\beta$ 是约化球面群的一个生成元。**外部输入（复 Bott 周期性）。** 对带基点的有限 CW 复形 $Z$，与 $\beta$ 作约化外积给出自然同构 $\widetilde K^0(Z)\to\widetilde K^0(S^2\wedge Z)$。这里取的是 Hatcher 中生成元的相反号，仍为同构。见 [Hatcher, Vector Bundles and K-Theory, v2.2, Theorem 2.11](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf#page=58)。

在负次数向左延伸的列中，用这份同构将相差两次的群识别，记 $K^1=K^{-1}$。从 $K^{-1}(A)$ 到 $K^0(X,A)$ 的 $\delta^1$ 就是 $c^*$。从 $K^0(A)$ 到 $K^1(X,A)$ 的 $\delta^0$ 先与 $\beta$ 作外积进入 $K^{-2}(A)$，再由 $\Sigma c$ 拉回。二重悬挂给每条空间箭头左侧增加同一个因子 $S^2$，外积的自然性使这些识别和所有箭头交换。因而以下六个箭头循环正合。
$$
\begin{aligned}
K^0(X,A)&\xrightarrow{q^*}K^0(X)\xrightarrow{i^*}K^0(A)
 \xrightarrow{\delta^0}K^1(X,A)\\
&\xrightarrow{q^*}K^1(X)\xrightarrow{i^*}K^1(A)
 \xrightarrow{\delta^1}K^0(X,A).
\end{aligned}
$$
当 $A=\varnothing$ 时，$A_+$ 是一点，$K^0(A)=K^1(A)=0$，$q^*$ 是相对群到绝对群的同构。若 $A=X$，相对群为零，两条 $i^*$ 为恒等。

### 次数附着怎样留下整数挠元

对保基点的胞腔映射 $f:V\to W$，先用约化映射柱把它写成子复形包含后接同伦等价。正合列于是适用于 $V\to W\to C_f$，其中 $C_f=W\cup_f CV$ 是约化映射锥。$W$ 到 $C_f$ 的包含诱导限制，塌缩 $W$ 的映射 $C_f\to\Sigma V$ 诱导连接。以 $f_m:S^1\to S^1$、$f_m(z)=z^m$ 为例，取 $m\ge2$。它的映射锥与 $M_m=S^1\cup_{f_m}D^2$ 带基点同伦等价，因为从后者缩去从基点到圆盘中心的一段锥线，就得到约化映射锥。$m=2$ 时，这是 $\mathbb{RP}^2$ 的圆盘附着模型，边界的对径识别给出二重覆盖。

由第十二章的圆周计算，$\widetilde K^0(S^1)=0$，而 $\widetilde K^1(S^1)=\widetilde K^0(S^2)=\mathbb Z\beta$。在后一个群上，$f_m^*$ 由悬挂 $\Sigma f_m$ 拉回。若线丛在二球面的拼接函数为 $g(z)$，沿 $\Sigma f_m$ 回拉后拼接函数为 $g(z^m)$，行列式的绕数乘 $m$。所以相关正合片段是
$$
0\longrightarrow\widetilde K^1(M_m)\longrightarrow
\mathbb Z\xrightarrow{\ \times m\ }\mathbb Z
\xrightarrow{\ c^*\ }\widetilde K^0(M_m)\longrightarrow0,
$$
其中 $c:M_m\to S^2$ 塌缩一骨架。故 $\widetilde K^1(M_m)=0$，$\widetilde K^0(M_m)=\mathbb Z/m$，生成元为 $c^*\beta$。由第十三章 $\beta^2=0$，拉回后的平方也为零。添回基点秩便得 $K^0(M_m)=\mathbb Z[u]/(mu,u^2)$，其中 $u=c^*\beta$。将附着映射的源、靶换成二球面后，此挠类出现在另一奇偶次，可在[练习 19.5](19_rational_chern_character_and_adams_eigenspaces.md#mb-exercise-ch19-ex05)对照。

### 球面生成元的单位归一

由 Bott 周期性与第十三章的三球面计算，
$$
\widetilde K^0(S^{2r})=\mathbb Z\beta^{\boxtimes r},\qquad
\widetilde K^1(S^{2r})=0\quad(r\ge1).
\tag{16.1}
$$
**外部输入（Chern 特征标）。** 使用自然的 $\operatorname{ch}:K^0(X)\to H^{\mathrm{even}}(X;\mathbb Q)$。它对直和可加，对张量积及外积相乘，并满足 $\operatorname{ch}([L])=\exp(c_1(L))$。这些性质可在复旗标丛上按线丛商计算，再由分裂原理读回原空间。它们用于下文校准球面生成元的整数倍。见 [Hatcher, Vector Bundles and K-Theory, v2.2, §4.1「The Chern Character」](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf#page=113)。

令 $h=c_1(\gamma_1^\vee)$，是定向的二次生成元，则 $\operatorname{ch}(\beta)=1-\exp(-h)=h$。在 $(S^2)^r$ 上，乘积类的特征标就是各因子所拉回的二次生成元的乘积；它正是压积球面 $S^{2r}$ 的顶次生成元的拉回。压积商在顶次上同调中给同构（只塌缩真因子含基点的胞腔），故 $\operatorname{ch}(\beta^{\boxtimes r})$ 是球面顶次的**单位**生成元，按这个积定向取正。

## 16.2　删去一个超平面，剩一个整数方向

令 $X_n=\mathbf{CP}^n$，$\gamma$ 为其重言复线丛，记
$$
x=1-[\gamma]\in K^0(X_n),\qquad h=c_1(\gamma^\vee).
$$
超平面 $X_{n-1}\hookrightarrow X_n$ 的补集为 $\mathbb C^n$：在最后坐标非零的图中将它归一为一。因此商 $X_n/X_{n-1}$ 是 $\mathbb C^n$ 的一点紧化 $S^{2n}$。普通上同调为 $\mathbb Z[h]/(h^{n+1})$：每个偶维胞腔各给一个自由生成元，超平面是 $\gamma^\vee$ 的一个横截面零集，连续取互相横截的 $j$ 个超平面给余维 $j$ 的射影子空间，故其对偶类是 $h^j$，在对应 $\mathbf{CP}^j$ 上度数为一。特别商映射 $q_n:X_n\to S^{2n}$ 拉回顶次生成元得到 $h^n$，可选球面的方向使符号为正。

**定理 16.1（整数射影 K 环）。** 对每个 $n\ge0$，
$$
K^0(X_n)=\mathbb Z[x]/(x^{n+1}),\qquad K^1(X_n)=0,
\tag{16.2}
$$
且限制到 $X_{n-1}$ 就把同名的 $x$ 送到同名的 $x$。

**证明。** $n=0$ 是点。用 $X_{n-1}\subset X_n$ 的长正合列、(16.1) 和归纳的奇次消失，得
$$
0\longrightarrow\widetilde K^0(S^{2n})
\xrightarrow{\ q_n^*\ }K^0(X_n)
\longrightarrow K^0(X_{n-1})\longrightarrow0,
\qquad K^1(X_n)=0 .
\tag{16.3}
$$
线丛的限制兼容，所以 $x^n$ 限制后为零。于是 $x^n=c\,q_n^*(\beta^{\boxtimes n})$，其中 $c$ 是整数。取适合商映射的球面定向（若有必要将球面生成元换号），右边生成元的特征标为 $h^n$。而 $\operatorname{ch}(x^n)=(1-e^{-h})^n=h^n$，更高幂已为零。因此 $c=1$，并非一般的非零倍。由 (16.3)，$1,x,\ldots,x^{n-1}$ 提升了商的一组整数基，加上 $x^n$ 后恰是 $K^0(X_n)$ 的整数基。最后 $x^{n+1}$ 同样落入核，只能是 $x^n$ 的整数倍，但其特征标为零，故此倍数为零。这完成环关系与无挠加法结构的归纳。$\square$

这里有理特征标只用来测准一个已知位于整数循环子群里的类。仅凭有理环的结构，不能判断 $x^n$ 是否为整数基；真正的完整性证据是球面顶次生成元的归一及 (16.3) 的短正合列。

## 16.3　低阶截断可以直接展开

在 $X_2$ 上，$\operatorname{ch}(x)=h-\tfrac12h^2$ 与 $\operatorname{ch}(x^2)=h^2$。所以有理类 $h$ 自己不在整数 K 类的像里：它需要 $x+\tfrac12x^2$。反过来，$[\gamma^\vee]=(1-x)^{-1}=1+x+x^2$，这里逆使用的是已证过的幂零关系，而不是无穷级数的收敛。下一章会在同一个整数环里算线丛圆周丛的挠元；那一步若改用有理数，就会把挠元全部丢掉。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 对 $X_2$，给出有理类 $u+a h+b h^2$ 是某个整数 K 类的 Chern 特征标的充要条件。用它判断 $1+h$、$2-3h+\tfrac32h^2$ 是否在像中。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 在 $\mathbf{CP}^2$ 上，用整数基写出 $[\gamma^{\otimes2}]+[(\gamma^\vee)^{\otimes2}]-2$，再给定任意整数 $m$ 展开 $[\gamma^{\otimes m}]$ 到二阶（负幂理解为对偶）。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $f:\mathbf{CP}^n\to\mathbf{CP}^n$ 满足 $f^*h=d h$。利用复线丛由第一 Chern 类分类，求 $f^*x$ 和 $f^*(x^n)$。$d$ 为负时同样处理，不假定 $f$ 是复解析映射。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 由射影空间在 $\ell$ 处的复切空间是 $\operatorname{Hom}(\ell,\mathbb C^{n+1}/\ell)$，推出切丛的 K 类。把 $n=2$ 时的结果写成整数基和 Chern 特征标。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 若 $0\le m<n$，计算 $K^0(\mathbf{CP}^n,\mathbf{CP}^m)$、$K^1(\mathbf{CP}^n,\mathbf{CP}^m)$，并把相对零次群标成绝对 K 环中的一个理想。用已知基证明限制满射。

</div>

<div data-mb-exercise="kt-disk-pair-connecting-map">

**练习 16.6。** 取 $(X,A)=(D^2,S^1)$，以边界上的一点为基点。求两个相对群，判断相对零次到绝对零次的箭头，并说明 $K^1(S^1)\to K^0(D^2,S^1)$ 是什么类型的同态。指出哪一种空间压缩给出这个连接。

</div>

<div data-mb-exercise="kt-degree-zero-cofiber">

**练习 16.7。** 沿常值于基点的 $f_0:S^1\to S^1$ 附着二胞腔。写出所得空间，并用余纤维正合列计算其两种约化 K 群，指出一骨架包含与塌缩一骨架在相关次数上的作用。

</div>
