# 第十章　删去边界以后，零循环还记得多少次数

在射影直线上，一个有理函数的零阶总能由极阶补偿。但如果删去无穷远点，某个极点就可能落在书写范围之外，原先不能消掉的点循环便可处处消掉。还有一种不同的变化：在有理数域上，一个闭点可能由不可约二次多项式定义，次数为二而不是一。把边界删去时，它消掉的是两单位的次数。本章精确描述这两种现象，并用有限态射解释为何推前时要乘剩余域的次数，而不是分歧指数。

## 10.1 闭点的次数与推前的校正因子

设 $k$ 为任意域，以下空间为分离、有限型的约化 $k$ 概形，可以不是射影的。闭点 $P$ 的剩余域 $\kappa(P)$ 是 $k$ 的有限扩张，记其次数为 $\deg_k[P]=[\kappa(P):k]$。反过来，有限剩余域扩张也刻画闭点：在含该点的仿射开集，其素理想的商嵌入这个有限维 $k$ 向量空间，商是有限维整环，故为域。若另有一个特化点，取后者的仿射邻域也会包含原点，极大性使二者必须相同。

用所有闭点生成群 $Z_0(X)$。沿用第九章对整曲线的正规化，使用有限型域上整曲线的正规化是有限的这一标准结果；正规曲线的闭点局部环是离散赋值环。对 $C\subset X$ 的一条闭整曲线及 $f\in k(C)^\times$，令 $\widetilde C\to C$ 为正规化，关系定义为
$$
\sum_{Q\in \widetilde C\ {\rm closed}}
\operatorname{ord}_Q(f)[\kappa(Q):\kappa(P)]\,[P],\qquad P=\nu(Q).
\tag{10.1}
$$
用全部这样的关系取商得到 $\mathrm{CH}_0(X)$。零极点有限，原因是 $f$ 及其倒数在某个非空开集上都正则，而一维有限型整空间上真闭集只有有限个点。此定义与第九章在代数闭域上的版本一致。

**引理 10.1（带剩余域次数的范数关系）。** 若 $\pi:C\to D$ 是正规整曲线之间的有限支配态射，则对 $f\in k(C)^\times$ 和闭点 $Q\in D$，
$$
\operatorname{ord}_Q\mathrm N_{k(C)/k(D)}(f)
=\sum_{P\mapsto Q}[\kappa(P):\kappa(Q)]\operatorname{ord}_P(f).
\tag{10.2}
$$
若 $t_Q$ 为局部参数，记 $e_P=\operatorname{ord}_P(\pi^*t_Q)$，则 $\sum_{P\mapsto Q}e_P[\kappa(P):\kappa(Q)]=[k(C):k(D)]$。

**证明。** 用第九章的局部算法：将目标局部化到 $R=\mathcal O_{D,Q}$，得到有限无挠、因而自由的 $R$-代数 $B$，自由秩为函数域扩张次数。若 $0\ne f\in B$，范数的阶为 $B/fB$ 的 $R$-长度（DVR 上对乘法矩阵消元）。在 $B$ 的每个极大理想处局部化，留下该处的一维赋值环长度 $\operatorname{ord}_P(f)$。关键是对应的单因子 $\kappa(P)$，作为 $R$-模的长度为 $[\kappa(P):\kappa(Q)]$，于是相加给 (10.2)。对商用范数的乘法性和阶的加法性延伸。取 $f=\pi^*t_Q$ 时，$B/t_QB$ 的 $R$-长度等于自由秩，得到第二式。

因此对**有限态射** $g:X\to Y$，逐点取 $g_*[P]=[\kappa(P):\kappa(g(P))]\,[g(P)]$，定义可下降到 $\mathrm{CH}_0$。理由是闭整曲线的像仍为闭整曲线（有限态射不能把曲线缩到点），正规化之间的诱导映射仍有限；后者可在仿射图上由有限整闭代数和正规化的有限性检查。由 (10.2)，正规化上的主除子被送到范数的主除子；推到最后的闭点时剩余域次数按塔式相乘，故 (10.1) 被送到关系。注意这一步乘的是剩余域次数，不是局部参数的分歧指数。

当 $X$ 本身真（例如射影）时，次数在 $\mathrm{CH}_0(X)$ 上定义良好。对每条闭整曲线的正规化，一个不属于代数常数的有理函数给到 $\mathbb P^1$ 的非常值有限态射；分子或分母正则的两种写法在每个 DVR 接合。由引理 10.1 的纤维次数公式，$0$ 与 $\infty$ 两条纤维的总次数相同，所以主除子次数为零。函数若在 $k$ 上代数，它和倒数在每个正常局部环中都整，从而都是单位，也没有零极。最后送回点时塔式次数相乘，仍为零。

## 10.2 局部化：开集新出现的关系来自边界

**定理 10.2（零循环的局部化）。** 设 $j:U\hookrightarrow X$ 是开包含，$i:Y\hookrightarrow X$ 是其约化闭补集。则
$$
\mathrm{CH}_0(Y)\xrightarrow{i_*}\mathrm{CH}_0(X)
\xrightarrow{j^*}\mathrm{CH}_0(U)\longrightarrow 0
\tag{10.3}
$$
正合。$j^*$ 删除边界点；$i_*$ 不一定单射。

**证明。** 闭包含是有限态射，故 $i_*$ 保持关系；$U$ 中的闭点在 $X$ 仍闭，所以点循环的限制满射。$X$ 中闭整曲线 $C$ 若不是被全部删去，$C\cap U$ 是 $U$ 的闭整曲线，且其正规化就是原正规化限制到该开集；局部化与整闭化相容，未删点的赋值及剩余域没有改变。因此一个关系限制后仍是关系，$j^*$ 定义良好，且 $j^*i_*=0$。

反过来，设 $z$ 的限制在 $\mathrm{CH}_0(U)$ 中为零。也就是说在点循环层面，$z|_U$ 等于有限条 $U$ 内闭整曲线提供的主除子关系之和。将这些曲线取在 $X$ 中的约化闭包，仍是整曲线，稠密开部分使函数域不变；把原有理函数分别看作闭包上的有理函数。它们在 $X$ 中产生的关系，限制回 $U$ 正是原先的关系。于是从 $z$ 扣掉这些关系后，只剩支撑在 $Y$ 的点循环，故原类在 $i_*$ 的像中。第 10.5 节将这一步推广到任意维数，并实际检验左端何时会丢掉类。

## 10.3 射影与仿射里的两个不同读数

**命题 10.3（基本计算）。** 对 $n\ge1$，
$$
\mathrm{CH}_0(\mathbb P^n_k)\cong\mathbb Z\quad\text{（按次数）},\qquad
\mathrm{CH}_0(\mathbb A^n_k)=0.
$$
若 $U=\mathbb P^n_k\setminus Y$，且 $d_Y$ 是 $Y$ 中闭点次数的最大公因子（若无点则取 $0$），则 $\mathrm{CH}_0(U)\cong\mathbb Z/d_Y\mathbb Z$。

**证明。** 固定射影空间内的一个 $k$-点 $O$。对任一闭点 $P$，设 $K=\kappa(P)$，$P$ 在基变换到 $K$ 后有一个指定的 $K$-点提升 $\widetilde P$；$O$ 也提升成 $K$-点 $\widetilde O$。若 $P=O$ 无需移动；否则用 $\mathbb P^n_K$ 上连二者的直线，在其中取主除子 $[\widetilde P]-[\widetilde O]$。该线的闭包含接到 $\mathbb P^n_K\to\mathbb P^n_k$ 是有限态射，因为后者是有限基变换。推回后得到 $[P]-[K:k][O]$ 为关系；第一项的剩余域扩张次数为一，第二项才是 $[K:k]$。故所有类由 $[O]$ 生成，次数在射影情形保持且 $\deg[O]=1$，给第一个同构。

在仿射空间，仍把闭点提升为一个 $K$-点，过它取一条 $K$-仿射直线，以该点作坐标零点。这条线上的坐标函数只有一个一阶零，极点在被删掉的无穷远点而不计。经同样的有限态射推回，就得到 $[P]=0$，证明第二式。最后在 (10.3) 中，边界形如 $[P]\in Z_0(Y)$ 的像，在 $\mathbb Z$ 下恰是它的次数；这些次数生成的子群为 $d_Y\mathbb Z$，故得最后一式。

**例 10.4。** 在 $\mathbb P^1_{\mathbb Q}$ 删去由 $t^2+1$ 给出的闭点 $P$。这是次数二的一个点而非两个有理点，此时 $\mathrm{CH}_0(U)\cong\mathbb Z/2\mathbb Z$。以保留的无穷远点为例，$\operatorname{div}(t^2+1)=[P]-2[\infty]$；限制到 $U$ 后可看到 $2[\infty]=0$。而 (10.3) 说明边界仅能造成偶数次数的关系，所以 $[\infty]$ 本身尚不为零。

## 10.4 循环如何记下正维分量

在曲面上，两条线可以成为相同的循环类，尽管各自经过不同的点。要像移动点那样移动线，可以在一个包含它们的曲面上取有理函数，比较这个函数的零曲线和极曲线。任意维数都用同一做法。局部计数的位置从曲线上的闭点换成了余维一子概形的泛点。

设 $k$ 为任意域，$X$ 为分离有限型 $k$ 概形，以下允许 $X$ 带幂零元、各分量维数不同。对整数 $d\geq0$，令 $Z_d(X)$ 为以 $X$ 中 $d$ 维的闭整子概形 $V$ 为基的自由阿贝尔群，生成元记为 $[V]$。只取有限和。$d<0$ 或没有相应维数的子概形时置 $Z_d(X)=0$。每个生成元都取约化结构，包括落在非约化 $X$ 的分量上的情形。这里使用有限型域上整概形的维数公式。非空开子概形与原整概形同维，闭整子概形的维数加其泛点的局部环维数等于环境整概形的维数。这些结论分别来自超越次数公式和余维公式。 [Stacks Project，引理 10.116.1–10.116.3](https://stacks.math.columbia.edu/tag/07NB)

给定一条 $d+1$ 维的闭整子概形 $W\subseteq X$ 和 $h\in k(W)^\times$。对每个 $d$ 维的闭整子概形 $V\subset W$，写 $\eta_V$ 为它的泛点，$A=\mathcal O_{W,\eta_V}$ 是一维 Noether 局部整环。取 $h=a/b$，其中 $a,b\in A\setminus\{0\}$，定义

$$
\operatorname{ord}_{V,W}(h)=\operatorname{length}_A(A/aA)-\operatorname{length}_A(A/bA).
\tag{10.4}
$$

非零非单位 $a$ 只落在 $A$ 的极大理想中，所以 $A/aA$ 为零维 Noether 局部环，长度有限。$a$ 为单位时长度为零。对两个非零元 $a,b$，有短正合列

$$
0\longrightarrow A/aA\xrightarrow{\ \times b\ } A/(ab)A
\longrightarrow A/bA\longrightarrow 0.
$$

首箭头单射用到 $b$ 可在整环中消去，末箭头的核正是其像。故长度对乘积可加。若 $a/b=a'/b'$，对等式 $ab'=a'b$ 用可加性，得到两个长度差相等。这也证明 $\operatorname{ord}_{V,W}(hh')=\operatorname{ord}_{V,W}(h)+\operatorname{ord}_{V,W}(h')$。

$h$ 与 $h^{-1}$ 在某个非空开子集上都正则，故非零系数只可能出现在其补集的余维一不可约分量上。若一个余维一闭整子概形包含于这个补集，它已是其中一个分量，因为环境整而补集为真闭子集。Noether 性保证这些分量只有有限多个。因此有主除子循环

$$
\operatorname{div}_W(h)=\sum_{\dim V=d}\operatorname{ord}_{V,W}(h)[V]\in Z_d(W).
$$

将这个循环按包含 $W\hookrightarrow X$ 送进 $Z_d(X)$，并让所有 $(W,h)$ 生成子群 $R_d(X)$。两个循环之差属于 $R_d(X)$ 时称它们有理等价，记 $\mathrm{CH}_d(X)=Z_d(X)/R_d(X)$。$X$ 与 $X_{\mathrm{red}}$ 的闭整子概形相同，关系用的函数域与局部环取自这些闭整子概形，所以二者的循环群、关系及 Chow 群在这一定义下自然识别。 [Stacks Project，主除子](https://stacks.math.columbia.edu/tag/02RO) · [Chow 群定义](https://stacks.math.columbia.edu/tag/02RV)

**命题 10.5（正规化上的阶如何合回去）。** 对上面的 $W,V$，设 $\nu:\widetilde W\to W$ 为正规化，$\widetilde v$ 遍历 $\eta_V$ 上方的点。则

$$
\operatorname{ord}_{V,W}(h)
  = \sum_{\widetilde v\mapsto\eta_V}
  [\kappa(\widetilde v):\kappa(\eta_V)]\operatorname{ord}_{\widetilde v}(h).
\tag{10.5}
$$

右边取正规化的一维局部环上的离散阶。特别地，$d=0$ 时读出式 (10.1)。

**证明。** 取上述局部环 $A$ 的整闭包 $B$。域上有限型概形的正规化有限，且正规化与局部化相容。因此 $B$ 是有限半局部 $A$-代数，其极大理想对应于这些 $\widetilde v$。各极大理想的局部环为一维正规 Noether 局部整环，故为离散赋值环。$A$ 与 $B$ 有相同分式域，故 $N=B/A$ 是只支撑在闭点的有限 $A$-模，长度有限。 [Stacks Project，引理 33.27.1](https://stacks.math.columbia.edu/tag/0BXR) · [引理 10.119.7](https://stacks.math.columbia.edu/tag/00PD)

对 $a\in A\setminus\{0\}$，对 $0\to A\to B\to N\to0$ 的各项乘 $a$。取核、余核得 $0\to N[a]\to A/aA\to B/aB\to N/aN\to0$。乘 $a$ 在有限长模 $N$ 上的核和余核等长，故 $A/aA$ 与 $B/aB$ 的 $A$-长度相等。对 $B/aB$ 取 $B$-模合成列，在各极大理想处局部化，留下的单因子数正是该离散赋值环上 $a$ 的阶。该处每个单因子是 $\kappa(\widetilde v)$，作为 $A$-模的长度为 $[\kappa(\widetilde v):\kappa(\eta_V)]$。相加得到 $a$ 的公式；对 $a/b$ 取长度之差，得到 (10.5)。$\square$

例如令 $W=\operatorname{Spec}k[t^2,t^3,z]$，令 $V$ 是 $t^2=t^3=0$ 的直线。在其泛点的局部环中，可把 $k(z)$ 作为系数域。写 $u=t^2,v=t^3$，则 $v^2=u^3$；模掉 $u$ 得 $k(z)[v]/(v^2)$，模掉 $v$ 得 $k(z)[u]/(u^3)$。两种局部长度分别为二和三，所以有理函数 $t=v/u$ 沿 $V$ 的阶为一。在直线补集上 $t$ 是单位，故 $\operatorname{div}_W(t)=[V]$。这个计算只用了泛点处的一维环，即使 $W$ 是曲面，也可以像曲线一样核对正规化上的阶。

## 10.5 开集上的循环与关系怎样延到整体

要把开集上的一个类延回整体，先延它的代表循环。要判断延回后余下什么，再延使代表有理等价的那些有理函数。两次都用闭包，但一次闭包取的是 $d$ 维分量，另一次取的是 $d+1$ 维的承载空间。

**定理 10.6（Chow 群的开闭局部化）。** 设 $i:Y\hookrightarrow X$ 为闭嵌入，$j:U=X\setminus |Y|\hookrightarrow X$ 为开补，$X$ 为分离有限型 $k$ 概形。对任意整数 $d$，包含与限制诱导正合列

$$
\mathrm{CH}_d(Y)\xrightarrow{i_*}\mathrm{CH}_d(X)
\xrightarrow{j^*}\mathrm{CH}_d(U)\longrightarrow 0.
\tag{10.6}
$$

等价地，$0\to\operatorname{im} i_*\to\mathrm{CH}_d(X)\to\mathrm{CH}_d(U)\to0$ 短正合。

**证明。** 先在循环群上考察包含与限制。若 $V$ 碰到 $U$，$V\cap U$ 在 $U$ 中闭整，同维；若 $V$ 全在边界，其限制为零。$U$ 内每个闭整子概形在 $X$ 中都有唯一约化闭包，且把闭包限制回 $U$ 就取回原子概形。包含 $U$ 内同一个闭整子概形为稠密开的两个闭整子概形，其支撑都是这个闭包，约化结构也相同。因此循环层面确有短正合列 $0\to Z_d(Y)\to Z_d(X)\to Z_d(U)\to0$。这里 $Y$ 的幂零结构不会改变生成元。

闭包含将 $Y$ 中的关系送到相同的主除子关系上，因为承载空间和它的局部环不变。对 $X$ 中的关系 $\operatorname{div}_W(h)$，若 $W\cap U\ne\varnothing$，沿 $U$ 保留下来的泛点的局部环与函数域都不变。故限制正是 $\operatorname{div}_{W\cap U}(h)$；若整个 $W$ 在边界，限制为零。于是两箭头下降到 Chow 群，并有 $j^*i_*=0$。

若 $z\in Z_d(X)$ 的类在 $U$ 上为零，则 $z|_U$ 可写成有限和 $\sum_\ell \operatorname{div}_{W_\ell}(h_\ell)$，其中 $W_\ell\subset U$ 是 $d+1$ 维闭整子概形。对每个 $W_\ell$ 取约化闭包 $\overline W_\ell\subset X$，它仍为 $d+1$ 维，且有相同的函数域。于是 $\operatorname{div}_{\overline W_\ell}(h_\ell)$ 正好把原关系延到 $X$。从 $z$ 扣掉这些延拓后，余下的循环限制为零，已来自 $Z_d(Y)$。取类可见 $\ker j^*=\operatorname{im}i_*$。代表循环的闭包已经给出 $j^*$ 的满射性。空开集、空边界和 $d<0$ 时，同样的描述给出对应的零项。$\square$ [Stacks Project，引理 42.19.3](https://stacks.math.columbia.edu/tag/02RX)

左端未必单射。例如 $X=\mathbb A_k^{d+1}$、$Y=(x_0=0)\cong\mathbb A_k^d$。没有比 $Y$ 更高维的承载空间，故 $\mathrm{CH}_d(Y)=\mathbb Z[Y]$。在 $X$ 中，$x_0$ 在 $Y$ 的泛点有一阶零，其余余维一处为单位，所以 $i_*[Y]=[\operatorname{div}_X(x_0)]=0$。这份边界类是在整体的 $(d+1)$ 维空间中被消掉的。

## 10.6 删掉超曲面以后，除子次数怎样变化

**命题 10.7（射影空间去掉边界后的余维一循环）。** 设 $n\geq1$，$Y\subsetneq\mathbb P^n_k$ 为闭子概形，$D_i$ 是支撑中维数为 $n-1$ 的整分量，$e_i$ 是它们的超曲面次数。则 $\mathrm{CH}_{n-1}(\mathbb P^n_k)\cong\mathbb Z$，由超平面类生成，且

$$
\mathrm{CH}_{n-1}(\mathbb P^n_k\setminus Y)\cong\mathbb Z/\gcd_i(e_i)\mathbb Z,
$$

无此类分量时取最大公因子为零。

**证明。** 仿射空间 $\mathbb A^n_k$ 的每个余维一整子概形由一个不可约多项式切出。由多项式环的唯一分解，它在相应高度一素理想处为局部参数，在其他高度一处为单位。因此每个这样的循环都是主除子，$\mathrm{CH}_{n-1}(\mathbb A^n_k)=0$。取仿射图 $x_0\ne0$，将 (10.6) 用于其补超平面 $H_\infty$，便知射影空间的余维一循环类由 $[H_\infty]$ 生成。

对每个余维一分量 $D\ne H_\infty$，把 $D\cap\mathbb A^n_k$ 的不可约方程齐次化。所得齐次多项式不被 $x_0$ 整除，且仍不可约，因为任何齐次因子去齐次化后要么给出原方程的非平凡因子，要么是常数，此时它本身只能是 $x_0$ 的纯幂乘常数。因此 $D$ 的闭包由该齐次方程给出，其次数是方程的次数。对任一 $f\in k(\mathbb P^n_k)^\times$，在仿射图上写为多项式之比，再分别齐次化到同一次数，得 $f=F/G$。在除子泛点，选一张该点所在的射影图，去齐次化的不可约因子给出局部参数。由 (10.4)，其阶是该因子在 $F,G$ 中的幂次之差。把每个阶乘以该因子的次数再相加，得到 $\deg F-\deg G=0$。相反，若 $D$ 的齐次方程为 $F_D$，则 $F_D/x_0^{e_D}$ 的主除子为 $[D]-e_D[H_\infty]$。故加权次数下降到 Chow 群，并将生成元 $[H_\infty]$ 送到一。

最后，$Y$ 中没有 $n$ 维承载空间，因而 $\mathrm{CH}_{n-1}(Y)=Z_{n-1}(Y)$，由 $[D_i]$ 生成。代进 (10.6)，这些生成元的像正是 $e_i$，所以得到所述商群。$\square$

例如在 $\mathbb P^2_{\mathbb Q}$ 删去二次曲线 $D=V(x_0x_2-x_1^2)$，余下一次维循环的群为 $\mathbb Z/2\mathbb Z$。若 $\ell$ 是任一非零线性式，$F_D/\ell^2$ 的主除子就是 $[D]-2[V(\ell)]$。这给出开集上两倍直线类为零的显式关系。这个 $D$ 有有理点，命题 10.3 因此给出同一开集的 $\mathrm{CH}_0=0$。同一条边界对不同维数的影响可以不同。

## 10.7 仿射直线如何拉回循环

在第十七章的 Schubert 分层里，每一步开补是一片仿射空间。要证明它只有顶维循环类，可以先看乘上一条仿射直线时，原有的循环能否生成全部新循环。

**命题 10.8（仿射直线的拉回满射）。** 若 $p:X\times_k\mathbb A^1_k\to X$ 为投影，$X$ 为分离有限型 $k$ 概形，则 $[W]\mapsto[W\times_k\mathbb A^1_k]$ 下降并给出满射

$$
p^*:\mathrm{CH}_{d-1}(X)\twoheadrightarrow\mathrm{CH}_d(X\times_k\mathbb A^1_k).
\tag{10.7}
$$

**证明。** 写 $t$ 为仿射直线坐标。先看一个关系 $\operatorname{div}_W(h)$。$W\times\mathbb A^1$ 的任一余维一子概形若支配 $W$，$h$ 在它的泛点处为单位。如果其像的闭包是 $W$ 的真闭子概形 $V$，由维数公式，$\dim V\le \dim W-1$，又因纤维维数至多一，只能有 $\dim V=\dim W-1$，且该分量就是 $V\times\mathbb A^1$。在后者泛点的局部环为 $A[t]_{\mathfrak m A[t]}$，其中 $A=\mathcal O_{W,\eta_V}$、$\mathfrak m$ 为其极大理想。它在 $A$ 上平坦，剩余域由 $\kappa(\eta_V)$ 换成 $\kappa(\eta_V)(t)$。对 (10.4) 的两个有限长商模，各自的合成列张量后仍为合成列，因此长度保持。于是 $\operatorname{div}_{W\times\mathbb A^1}(h)$ 正是将原关系逐分量乘上一条仿射直线，映射下降到 Chow 群。

给定 $X\times\mathbb A^1$ 内的一条 $d$ 维整循环分量 $T$，取像的约化闭包 $W\subseteq X$。它在 $W$ 的泛点上的纤维是 $\mathbb A^1_{k(W)}$ 的闭整子概形。若该纤维维数为一，它是全仿射直线，故 $T=W\times\mathbb A^1$。若维数为零，$\dim W=d$，该纤维由一个首一不可约多项式 $G(t)\in k(W)[t]$ 切出。将 $G$ 看成 $W\times\mathbb A^1$ 上的有理函数，它的主除子中，支配 $W$ 的分量只有 $T$ 且系数为一，因为 $k(W)[t]_{(G)}$ 中 $G$ 是参数。其余分量仍有维数 $d$，像的闭包 $V$ 是 $W$ 的真闭子概形，故维数同上所算，只能是 $V\times\mathbb A^1$。于是从主除子关系可把 $[T]$ 换成这些拉回类的整数线性组合。两种情形涵盖了所有生成元，给出满射。$\square$ [Stacks Project，引理 42.32.1](https://stacks.math.columbia.edu/tag/02TT)

例如在 $\mathbb P^1_x\times\mathbb A^1_t$，令 $T$ 为 $t=1/x$ 的图的闭包。函数 $t-1/x$ 在泛点纤维上的零是这个图给出的点。在 $x=0$ 的纤维上，分子 $xt-1$ 在泛点为单位，分母 $x$ 有一阶零，故这一整条纤维的系数为 $-1$。在其他纤维上，$1/x$ 正则，代入的 $t-1/x$ 在泛点不为零。故 $\operatorname{div}(t-1/x)=[T]-[\{0\}\times\mathbb A^1]$。图的闭包与一条竖直纤维给出同一个一维循环类。

从一点出发反复应用满射 (10.7)，得到 $\mathrm{CH}_d(\mathbb A^r_k)=0$ 对 $d<r$ 成立，$\mathrm{CH}_r(\mathbb A^r_k)$ 则由整片仿射空间自由生成，因为不存在 $r+1$ 维关系。由此，[第十七章](17_tautological_chern_classes_and_grassmannian_chow_ring.md#173这就是全部关系)每次添一个仿射胞腔时，可实际用闭包提升其生成元。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在 $\mathbb P^1_{\mathbb Q}$ 同时删去 $t^2+1$ 与 $t^4-2$ 的两个闭点。求开集的零循环群；写出一个约化后消掉两倍无穷远点的具体主除子，并说明为什么不能只消掉一倍。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 从上一题的开集中再删去 $t^3-2$ 的闭点。计算新群，并用具体分式在开集内将一个无穷远点写成主除子的整数倍。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 设 $U\subseteq\mathbb A^1_k$ 是任意非空开集。用局部化和直接写函数这两种方法证明 $\mathrm{CH}_0(U)=0$，注意 $k$ 不必代数闭。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 在 $\mathbb Q$ 上用 $u=t^2$ 定义两条射影直线之间的有限态射，在 $u=2$ 上方求闭点数、剩余域度数和分歧指数。再对源函数 $t^2-2$ 核对其范数在该点的阶，说明为什么不能将分歧指数替代剩余域次数。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 在 $\mathbb P^2_{\mathbb R}$ 删去二次曲线 $X^2+Y^2+Z^2=0$。求剩余开集的零循环群，并解释删去的曲线没有实点，为什么仍然会改变该群。

</div>

<div data-mb-exercise="ch10-ex06">

**练习 10.6。** 设 $D=V(F)$ 是 $\mathbb P^3_{\mathbb Q}$ 中的整三次曲面，$L$ 是不包含于 $D$ 的一条直线。令 $U=\mathbb P^3_{\mathbb Q}\setminus(D\cup L)$。计算 $\mathrm{CH}_2(U)$ 和 $\mathrm{CH}_3(U)$，并用一个齐次方程的比写出开集上消掉三倍平面类的关系。直线分量在哪一步失去影响？

</div>

<div data-mb-exercise="ch10-ex07">

**练习 10.7。** 取域 $k$ 中相异的 $a,b$，在 $\mathbb P^1_x\times_k\mathbb A^1_t$ 令 $T$ 为 $t=(x-a)/(x-b)^2$ 的图的闭包。逐分量计算函数 $t-(x-a)/(x-b)^2$ 的主除子，并由此将 $[T]$ 写成竖直循环的类。说明无穷远纤维是否出现。

</div>
