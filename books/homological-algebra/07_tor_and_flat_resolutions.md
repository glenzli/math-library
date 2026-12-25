# 第七章　Tor 与平坦分解

把整数模的单射 $\mathbb Z\xrightarrow{\times m}\mathbb Z$ 与 $\mathbb Z/n$ 张量，所得仍是乘 $m$，却可能出现一个新核。例如 $m=n=2$ 时，这个箭头变成零映射。若将原单射和余核一起看成自由分解，新核就是张量后的一次同调。还可以把分解改放在张量的另一边，逐次相加的双复形说明为什么两次计算得到同一个对象。

## 7.1 张量在哪一边取分解

设 $R$ 为含幺环，$M$ 为右 $R$-模，$N$ 为左 $R$-模。张量 $M\otimes_R N$ 是阿贝尔群。给定 $N'\xrightarrow{j}N\xrightarrow{q}N''\to0$，有 $N''=N/j(N')$。令 $J$ 为 $M\otimes_R N$ 中由所有 $x\otimes j(y)$ 生成的子群。将 $(x,[z])$ 送到 $[x\otimes z]$ 给出到 $(M\otimes_R N)/J$ 的平衡映射，它对代表元的选择无关，因为增加 $j(y)$ 只增加一个属于 $J$ 的元素。它诱导的张量映射与 $1_M\otimes q$ 诱导的商映射在纯张量的生成元上互为逆。故 $M\otimes_R N''$ 正是 $1_M\otimes j$ 的余核。对右模变量作同样的商构造，张量在两个变量分别右正合。右模 $M$ 为平坦，若 $M\otimes_R-$ 正合。左模 $N$ 的平坦性由 $-\otimes_R N$ 正合定义。

自由右模与左模均平坦。以自由右模为例，取张量后得到按基编标的直和，有限支撑保证正合性逐坐标验证。直和项亦平坦，因为张量保持直和，且直和中的分量可用包含与投影取出。故投射模平坦。

**定义 7.1（Tor）**　取左模投射分解 $P_\bullet\to N$，设

$$
\operatorname{Tor}^R_j(M,N)=H_j(M\otimes_R P_\bullet),\qquad j\ge0.
$$

第五章给出选择无关性、双变量共变性以及 $\operatorname{Tor}_0^R(M,N)\cong M\otimes_R N$。对应右模变量，有另一个候选 $H_j(Q_\bullet\otimes_R N)$，其中 $Q\to M$ 是右模投射分解。

## 7.2 沿有限对角线比较

设 $D_{p,q}$ 是第一象限的阿贝尔群双复形，横微分 $a:D_{p,q}\to D_{p-1,q}$，纵微分 $b:D_{p,q}\to D_{p,q-1}$，满足 $a^2=b^2=0$、$ab=ba$。约定负指标项为零。总复形定义为

$$
(\operatorname{Tot}D)_n=\bigoplus_{p+q=n}D_{p,q},
\qquad d|_{D_{p,q}}=a+(-1)^p b.
$$

混合项在 $d^2$ 中符号相反，所以平方为零。此处每条对角线有有限个项。

**引理 7.2（逐行增广）**　若每行可增广到一个复形的项 $E_q$，得到正合的 $\cdots\to D_{1,q}\to D_{0,q}\xrightarrow{\epsilon}E_q\to0$，纵微分与增广交换，则总复形到 $E_\bullet$ 的增广是拟同构。

**证明**　把 $E_q$ 放到列 $p=-1$，纵微分取 $-d^E$，横微分从列零过去取 $\epsilon$。扩充总复形 $T$ 的微分仍平方为零，因为 $d^E\epsilon=\epsilon b$。任给 $T$ 中一个 $n$ 次循环，取其中最高的非零行 $q$。该行的分量被横微分消去，因为上一行为空。若它在列 $-1$，则横微分已经为零。由增广行的正合性，此分量等于右边相邻项中某个元素的横微分。用该元素的总边界从循环中减去它，新增项只会出现在低一行。重复此步，行指标有限下降到零以下，故原循环是边界。$T$ 无环。

现在有短正合复形列 $0\to E[-1]\to T\to\operatorname{Tot}D\to0$。第三章的连接态射在次数 $n$ 给出 $H_n(\operatorname{Tot}D)\to H_n(E)$，公式就是在列零作增广。因为 $T$ 无环，这个态射是同构。证毕。

同一引理可以按列使用。交换 $p,q$ 后，在 $D_{p,q}$ 上乘 $(-1)^{pq}$ 给出两种总微分之间的链同构。对 $a$，两边符号分别相差 $(-1)^{(p-1)q}$ 和 $(-1)^{pq+q}$，二者相等。对 $b$，旧总微分的符号与变换合成后为 $(-1)^{p+p(q-1)}=(-1)^{pq}$，也与新总微分相符。换向的增广在边缘坐标为零处不受变号影响。

## 7.3 Tor 的平衡性与平坦分解

**定理 7.3（平衡性）**　若 $Q_\bullet\to M$ 与 $P_\bullet\to N$ 分别是右、左模的投射分解，则自然地

$$
H_j(M\otimes_R P_\bullet)\cong
H_j(Q_\bullet\otimes_R N).
$$

在上述任一计算中，可将所用投射分解换为正合的平坦增广分解。

**证明**　取 $D_{p,q}=Q_p\otimes_R P_q$。由于每个 $P_q$ 平坦，横行增广到 $M\otimes_R P_q$ 后正合。由于每个 $Q_p$ 平坦，纵列增广到 $Q_p\otimes_R N$ 后正合。引理 7.2 在两个方向给出

$$
M\otimes_R P_\bullet
\longleftarrow\operatorname{Tot}(Q_\bullet\otimes_R P_\bullet)
\longrightarrow Q_\bullet\otimes_R N
$$

两条拟同构。左箭头在 $p=0$ 上用 $Q_0\to M$，右箭头在 $q=0$ 上用 $P_0\to N$，其余分量送到零。因为交换总复形的符号 $(-1)^{pq}$ 在这两个边缘均为 $1$，右增广无需额外变号。

给定 $(u,v):(M,N)\to(\overline M,\overline N)$，选比较提升 $U:Q\to\overline Q$、$V:P\to\overline P$。分量 $U_p\otimes V_q$ 与横、纵微分分别交换，故给出总复形映射；与两端增广复合分别给出 $u\otimes V$ 与 $U\otimes v$。这两个方块在同调上交换。若更换 $U$ 或 $V$，两端的同调映射不变，因为各提升链同伦且固定另一端的张量函子保持链同伦。中间比较在同调上也由任一个增广同构确定。取 $u,v$ 为恒等并在两边用不同模型，得到平衡同构与比较同构相容。

若把 $P$ 换为一份正合的平坦分解，逐行正合仍由其分量平坦性得到，逐列正合仍由 $Q$ 的平坦性得到。用这个总复形和投射模型的总复形都比较到 $Q_\bullet\otimes_RN$，即可计算同一个 Tor。右边使用平坦分解时交换横纵。证毕。

**推论 7.4**　对任意一个变量的短正合列，有自然的 Tor 长正合列。例如 $0\to M'\to M\to M''\to0$ 给出

$$
\cdots\to\operatorname{Tor}^R_1(M',N)\to\operatorname{Tor}^R_1(M,N)
\to\operatorname{Tor}^R_1(M'',N)\to M'\otimes_RN
\to M\otimes_RN\to M''\otimes_RN\to0.
$$

**证明**　固定 $P_\bullet\to N$ 时，每个 $P_q$ 平坦，所以原短正合列与 $P_q$ 张量后短正合。对所得复形短正合列应用第三章定理 3.2。对于左模变量的短正合列，固定右模分解并用定理 7.3 识别同调。证毕。

特别地，$N$ 平坦当且仅当 $\operatorname{Tor}^R_1(M,N)=0$ 对所有右模 $M$ 成立。若 $N$ 平坦，用只在零次有 $N$ 的平坦分解计算即得消失。若一次 Tor 全部为零，推论 7.4 使每个张量后的左端箭头为单射。结合右正合性便得平坦。

## 7.4 张量后的两个具体核

在整数模上用 $P(m)$ 计算与 $\mathbb Z/n$ 的张量，得到两项复形 $\mathbb Z/n\xrightarrow{\times m}\mathbb Z/n$。设 $g=\gcd(m,n)$，其中 $m,n\ge2$，则一次同调是由 $[n/g]_n$ 生成的阶 $g$ 群。零次同调为该箭头的余核，同构于 $\mathbb Z/g$。所以 $\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/n,\mathbb Z/m)\cong\mathbb Z/g$，高于一次的 Tor 为零。

可在双复形里看清两种坐标的对应。取右模 $\mathbb Z/n$ 的分解为乘 $n$，左模 $\mathbb Z/m$ 的分解为乘 $m$。令 $u,v$ 分别是 $D_{1,0},D_{0,1}$ 的标准生成元，令 $w$ 生成 $D_{0,0}$。于是 $du=nw$、$dv=mw$，一次循环由 $c=(n/g)v-(m/g)u$ 生成。$D_{1,1}$ 的标准生成元的微分为 $nv-mu=gc$。往 $M\otimes_RP_\bullet$ 增广时 $u$ 消失而 $v$ 留下，故 $[c]$ 映到 $[n/g]_n$。往 $Q_\bullet\otimes_RN$ 增广时 $v$ 消失，故它映到 $[-m/g]_m$。这个负号来自总微分在列一的纵分量。

设 $R=k[t]$，其中 $k$ 为域，计算 $R/(t^a)$ 与 $R/(t^b)$ 的张量，$a,b\ge1$。对第一项取 $R\xrightarrow{\times t^a} R$ 的两项分解，乘 $t^a$ 单射因为 $k[t]$ 是整环。与 $R/(t^b)$ 张量后，一次同调是理想

$$
(t^{\max(0,b-a)})/(t^b)\subset R/(t^b).
$$

事实上，一个类乘 $t^a$ 后为零恰在其代表可被 $t^{\max(0,b-a)}$ 整除时成立。这个理想由 $t^{\max(0,b-a)}$ 的类生成，湮没理想为 $(t^{\min(a,b)})$。所以一次 Tor 与零次张量均同构于 $R/(t^{\min(a,b)})$。这里出现了一次 Tor 的正合修正项，但二次以上仍消失，因为分解只有两项。

**例 7.1（连接像就是张量出现的新核）**　固定左模 $N=\mathbb Z/n$，对右模短正合列 $0\to\mathbb Z\xrightarrow{\times n}\mathbb Z\to\mathbb Z/n\to0$ 应用推论 7.4。用左模分解 $\mathbb Z\xrightarrow{\times n}\mathbb Z$，右端复形的一次循环 $[1]_n$ 可提升为中间复形的一次元素 $1$。微分将它送到零次的 $n$，这正是左箭头在 $1$ 上的值。因此连接箭头

$$
\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/n,N)
\longrightarrow\mathbb Z\otimes_{\mathbb Z} N
$$

送 $[1]_n$ 到 $[1]_n$。下一个箭头在 $N$ 上乘 $n$，所以它的核是全部 $N$，正好由这一连接像给出。这里使用的坐标是固定左模分解所得的坐标，若改用右模分解，则按前面两个增广的比较转换生成元。

## 7.5 同一份整数呈示的 Tor 与 Ext

设 $M=\operatorname{coker} A$，$N=\mathbb Z/6$，取以下整数矩阵。

$$
A=\begin{pmatrix}2&4\\4&2\end{pmatrix},\qquad
U=\begin{pmatrix}1&0\\2&-1\end{pmatrix},\qquad
V=\begin{pmatrix}1&-2\\0&1\end{pmatrix},\qquad UAV=\operatorname{diag}(2,6).
$$

$U,V$ 的行列式分别为 $-1,1$，因而都是整数换基。$U$ 把 $M$ 识别为对角矩阵的余核 $\mathbb Z/2\oplus\mathbb Z/6$，同时原矩阵因两个对角项均非零而单射。因此 $Q_1=\mathbb Z^2\xrightarrow{A}Q_0=\mathbb Z^2$ 是 $M$ 的自由分解。张量复形的微分是模 $6$ 后的 $A$。在新坐标中两个分量分别乘 $2$ 和 $6$。写 $N[d]=\{x\in N:dx=0\}$，则

$$
\operatorname{Tor}_1^{\mathbb Z}(M,N)\cong N[2]\oplus N[6],\qquad
M\otimes_{\mathbb Z}N\cong N/2N\oplus N/6N.
$$

一次循环的生成元在旧关系坐标中为 $V(3,0)^{\mathsf T}=(3,0)^{\mathsf T}$ 和 $V(0,1)^{\mathsf T}=(-2,1)^{\mathsf T}$，分别有阶 $2,6$。对短正合列 $0\to\mathbb Z\xrightarrow{\times6}\mathbb Z\to N\to0$ 应用 $Q_\bullet\otimes_{\mathbb Z}(-)$。在整数坐标提升这两个循环后，$A$ 分别把它们送到 $(6,12)^{\mathsf T}$ 和 $(0,-6)^{\mathsf T}$。除以 $6$ 并取在 $M$ 中的类，得到连接映射 $\operatorname{Tor}_1(M,N)\to M$ 的两个值，分别是 $[(1,2)^{\mathsf T}]$ 和 $[(0,-1)^{\mathsf T}]$。施加 $U$ 后正好是 $M\cong\mathbb Z/2\oplus\mathbb Z/6$ 的两个标准生成元。

对同一份分解取 $\operatorname{Hom}_{\mathbb Z}(-,N)$。把泛函写成行向量，则上链微分是 $\mu\mapsto\mu A$。在新基中，零次泛函写成 $\mu U^{-1}$，一次泛函写成 $\lambda V$。两种写法确实相容，因为 $(\mu U^{-1})(UAV)=(\mu A)V$。所以

$$
\operatorname{Hom}_{\mathbb Z}(M,N)\cong N[2]\oplus N[6],\qquad
\operatorname{Ext}^1_{\mathbb Z}(M,N)\cong N/2N\oplus N/6N.
$$

例如旧关系上的泛函 $(1,0)$ 在新基上取值 $(1,-2)$，代表 Ext 中的类 $([1]_{N/2N},[-2]_{N/6N})$。若给它加一个余边界 $\mu A$，在新基上增加的正是第一分量中 $2$ 的倍数和第二分量中 $6$ 的倍数，故此类保持。这里 Tor 记录张量后落入微分核的关系坐标，Ext 将关系上的泛函按来自生成元的限制取商。

由第六章的推出公式，这个泛函 $\lambda=(1,0)$ 对应的扩张中项是 $(N\oplus Q_0)/\{(-\lambda(u),Au):u\in Q_1\}$。$N$ 的包含为单射，因为 $A$ 单射。到 $M$ 的箭头投影到 $Q_0$ 再取余核，且一旦第二坐标形如 $Au$，即可把对应类 $[(b,Au)]$ 写为 $[(b+\lambda(u),0)]$，所以核恰是 $N$。以 $f_1,f_2$ 记在新基下选的两个生成元的提升，关系为 $2f_1=\bar 1$ 和 $6f_2=\overline{-2}$，右端均在 $N$ 内。若扩张分裂，则 $M$ 中阶二的第一个生成元可以提升为阶二的元素。任一这种提升都形如 $f_1+b$，但其二倍 $\bar 1+2b$ 在 $\mathbb Z/6$ 中不会是零。故这个类对应一条不分裂的短正合列。

**延伸算例（离散凝聚群）。** 给 $M,N$ 赋离散拓扑，以 $\underline{M},\underline{N}$ 表示相应的凝聚群，令 $R=\underline{\mathbb Z}$。《凝聚数学讲义》卷一命题 8.6 给出离散凝聚化的正合性与投射性，从而保证 $R^2\xrightarrow{A}R^2$ 仍是 $\underline M$ 的投射分解。其与 $\underline N$ 的张量微分仍是整数矩阵 $A$ 在 $\underline N^2$ 上的作用。凝聚化保持前面普通复形的核和余核，因而得到

$$
\operatorname{Tor}_1^R(\underline M,\underline N)
  \cong\underline{N[2]\oplus N[6]}.
$$

这是凝聚群的同构。在紧 Hausdorff 测试空间 $T$ 上，右边取值于从 $T$ 到有限离散群 $N[2]\oplus N[6]$ 的连续映射。另一方面，凝聚阿贝尔群范畴中的 $\operatorname{Ext}^1_{\mathbf{CondAb}}(\underline M,\underline N)$ 是一个普通阿贝尔群，按同一命题由 $N=\underline N(*)$ 上的一次 Hom 余核算出，仍得 $N/2N\oplus N/6N$。这个转接用到了离散源、有限自由分解和单点取值的正合性。

## 7.6 张量复形的 Künneth 公式

设 $R$ 是主理想整环，$C$ 是逐次有限自由的 $R$-链复形，$D$ 是任意 $R$-链复形。张量复形用直和总化，微分在 $C_p\otimes_R D_q$ 上为 $d_C\otimes 1+(-1)^p1\otimes d_D$。下面把张量后的同调分成闭链的张量和一次 Tor 两部分。

**定理。** 对每个总次数 $n$ 有自然短正合列

$$
0\longrightarrow\bigoplus_{p+q=n}H_p(C)\otimes_R H_q(D)
\longrightarrow H_n(C\otimes_R D)
\longrightarrow\bigoplus_{p+q=n-1}\operatorname{Tor}_1^R(H_p(C),H_q(D))
\longrightarrow0.
$$

**证明。** 记 $Z_p=\ker d^C_p$、$B_p=\operatorname{im}d^C_{p+1}$。有限自由模的子模自由，可按自由模秩归纳证明。将子模投影至最后一个坐标，像是一个主理想。若像非零，从子模中取一个生成元的提升，便把这份秩一自由商分裂出来。投影的核位于少一个坐标的自由模中，故由归纳自由。于是 $Z_p,B_p$ 都是自由模。

令 $Z$ 为以 $Z_p$ 作各次项、微分为零的复形，令 $W_p=B_{p-1}$，同样取零微分。微分 $C_p\to B_{p-1}$ 给出逐次可分裂的短正合复形列 $0\to Z\to C\to W\to0$。和 $D$ 张量后保持短正合。由于 $Z_p,W_p$ 自由，两端的同调分别由 $Z_p$ 与 $W_p$ 和 $H_q(D)$ 的张量按总次数求和。

计算连接同态。取 $b\in B_p$、闭链 $z\in D_q$，则 $b\otimes[z]$ 位于 $H_{p+q+1}(W\otimes D)$。选 $c\in C_{p+1}$ 使 $d_Cc=b$，用 $c\otimes z$ 提升。它的边界是 $b\otimes z$，因为 $d_Dz=0$。所以连接同态在每对 $(p,q)$ 上恰是 $B_p\hookrightarrow Z_p$ 与 $H_q(D)$ 的张量。它的余核为 $H_p(C)\otimes H_q(D)$。其核由自由分解 $0\to B_p\to Z_p\to H_p(C)\to0$ 计算，正是 $\operatorname{Tor}_1^R(H_p(C),H_q(D))$。

从长正合列取这一连接箭头的余核与下一连接箭头的核，得到所述短正合列。左箭头把闭链类的张量 $[x]\otimes[z]$ 送到 $[x\otimes z]$。右箭头来自 $C\to W$，在每一对次数进入相应的 Tor 核。这些比较与链映射交换，因为限制到闭链、边界以及取连接同态都是自然的。证毕。

若 $D=N[0]$，其中 $N$ 为在零次的单个模，就得到同调的泛系数短正合列

$$
0\longrightarrow H_n(C)\otimes_R N\longrightarrow H_n(C\otimes_RN)
\longrightarrow\operatorname{Tor}_1^R(H_{n-1}(C),N)\longrightarrow0.
$$

选择分裂 $C_j\cong Z_j\oplus B_{j-1}$，微分成为 $(z,b)\mapsto(b,0)$，这里把 $b$ 包含进 $Z_{j-1}$。张量后，闭链的第一分量任意，第二分量位于 $B_{j-1}\otimes N\to Z_{j-1}\otimes N$ 的核。边界全部在第一分量内。因此选择好这些坐标后，短正合列分裂，其第二个直和分量正是所求 Tor。

## 7.7 对偶复形的泛系数公式

沿用同一个 $C$。对 $R$-模 $N$，将 $\operatorname{Hom}_R(C_j,N)$ 放在上链次数 $j$，微分定义为预复合 $d^C_{j+1}$。于是有自然短正合列

$$
0\longrightarrow\operatorname{Ext}^1_R(H_{n-1}(C),N)
\longrightarrow H^n(\operatorname{Hom}_R(C,N))
\longrightarrow\operatorname{Hom}_R(H_n(C),N)\longrightarrow0.
$$

右箭头把上闭链限制到 $Z_n$，再经 $B_n$ 取商。上边界在 $Z_n$ 上为零。对任一 $H_n(C)\to N$，先沿 $Z_n\to H_n(C)$ 拉回，再用 $C_n\to Z_n$ 的分裂投影延拓，得到一个上闭链。所以右箭头满，所选投影还给出分裂。

若一个上闭链的求值为零，则它在 $Z_n$ 上为零，唯一写成 $\lambda d^C_n$，其中 $\lambda:B_{n-1}\to N$。它是上边界当且仅当 $\lambda$ 可以延拓到 $C_{n-1}$。由 $C_{n-1}/Z_{n-1}$ 自由，此条件又等价于延拓到 $Z_{n-1}$。因此核由 $\operatorname{Hom}(B_{n-1},N)$ 模掉从 $Z_{n-1}$ 来的同态给出，正是第 6.1 节的 Ext 余核。表示公式 $\lambda\mapsto[\lambda d^C_n]$ 与系数变化以及链映射的前复合相容，所以核的识别自然。

两条泛系数列的分裂确实会受链坐标选择影响。取只在次数 $1,0$ 非零的整数链复形，令 $C_1=\mathbb Z e\oplus\mathbb Z f$、$C_0=\mathbb Z g$，取 $d(e)=mg$、$d(f)=0$，其中 $m\ge2$。链自同构 $e\mapsto e+f$、$f\mapsto f$、$g\mapsto g$ 在所有同调群上为恒等。在整数系数的上同调中，用在 $e$ 上的模 $m$ 取值及在 $f$ 上的整数取值记一次类 $(a,b)$。拉回把它改为 $(a+b,b)$。右侧 Hom 的生成元 $b=1$ 的任何提升都会被改动，因此不存在与所有链映射相容的分裂。

对同一复形改取 $N=\mathbb Z/m$ 的张量，微分成为零，$H_1(C\otimes N)=Ne\oplus Nf$。通往 Tor 的映射取 $e$ 的坐标，映到 $1$ 的任一类形如 $e+bf$，也被该自同构改动。这给出同调一侧同样的自然性障碍。

## 7.8 何时可以把分解截在平坦模上

第 7.3 节用一次 Tor 检验平坦性。若一次 Tor 已经非零，还可以问第几步的关系模开始平坦。沿用右模 $M$、左模 $N$ 的约定，定义 $\operatorname{fd}_R N$ 为使 $N$ 存在长度至多 $d$ 的平坦分解的最小整数 $d\ge0$。在这条正合增广列中，$d$ 以上的平坦项都为零。若没有有限分解，记为 $\infty$。零模取长度 $0$。对右模定义 $\operatorname{fd}_{R^{\mathrm{op}}}M$。

**命题 7.5（平坦分解的长度判据）。** 对整数 $d\ge0$ 和左模 $N$，$\operatorname{fd}_R N\le d$ 当且仅当对每个右模 $M$ 都有 $\operatorname{Tor}^R_{d+1}(M,N)=0$。

**证明。** 如果有长度至多 $d$ 的平坦分解，定理 7.3 允许在该分解上计算 Tor，故高于 $d$ 的各次 Tor 都消失。

反之，选任意投射分解，将它写成短正合列 $0\to K_{i+1}\to P_i\to K_i\to0$，其中 $K_0=N$。因 $P_i$ 平坦，推论 7.4 给出 $\operatorname{Tor}^R_{j+1}(M,K_i)\cong\operatorname{Tor}^R_j(M,K_{i+1})$，其中 $j\ge1$。连用 $d$ 次（$d=0$ 时取恒等）后，假设化为 $\operatorname{Tor}^R_1(M,K_d)=0$ 对任意右模 $M$ 成立。第 7.3 节的一次 Tor 判据表明 $K_d$ 平坦。于是保留 $P_0,\ldots,P_{d-1}$ 并以 $K_d$ 作最后一项，就给出长度至多 $d$ 的平坦分解。若 $d=0$，直接用平坦模 $K_0=N$ 作零次分解。证毕。

对右模用同一命题时，依据 $M\otimes_R N\cong N\otimes_{R^{\mathrm{op}}}M$ 翻转两个因子。翻转在用左 $R^{\mathrm{op}}$-模分解时逐项成立，再由定理 7.3 的平衡性得到 $\operatorname{Tor}^R_j(M,N)\cong\operatorname{Tor}^{R^{\mathrm{op}}}_j(N,M)$。因此左模与右模的平坦维数上确界相等。两者的 $\le d$ 判据都是 $\operatorname{Tor}_{d+1}^R(M,N)=0$ 对全部右模 $M$ 与左模 $N$ 成立。这个共同上确界称为 $R$ 的**弱全局维数**。投射模平坦，故它至多等于左全局维数，也至多等于右全局维数。

**例 7.2（有理数模的两种分解长度）。** $\mathbb Q$ 是平坦 $\mathbb Z$-模。对任意阿贝尔群 $A$，$\mathbb Q\otimes_{\mathbb Z} A$ 可写成分式群 $S^{-1}A$，其中 $S=\mathbb Z\setminus\{0\}$。将 $(a/b)\otimes x$ 送到 $ax/b$，逆向将 $x/b$ 送到 $(1/b)\otimes x$。若两份分式因 $u(b'x-bx')=0$（$u\in S$）相等，则它们的逆像可写成共同的第一因子 $1/(ubb')$ 分别张量 $ub'x$ 和 $ubx'$，所以相等。两个构造在分式和纯张量生成元上互逆。若 $A\hookrightarrow B$ 是单射，分式 $x/b$ 在 $S^{-1}B$ 中为零，意味着某个 $u\in S$ 杀掉 $x$ 的像，由单射性可知 $ux=0$ 已在 $A$ 成立。张量保持单射，结合右正合性得到 $\operatorname{fd}_{\mathbb Z}\mathbb Q=0$。

任意同态 $f:\mathbb Q\to\mathbb Z$ 都为零，因为每个 $f(q)$ 被每个正整数 $n$ 整除，商可取为 $f(q/n)$。因此 $\mathbb Q$ 无法嵌入自由阿贝尔群，后者的各坐标投影会把任何这样的嵌入变成零。投射模是自由模的直和项，所以 $\mathbb Q$ 的投射维数至少为 $1$。为求上界，令 $F=\bigoplus_{n\ge0}\mathbb Z e_n$，考虑

$$
0\longrightarrow F\xrightarrow{D}F\xrightarrow{\epsilon}\mathbb Q\longrightarrow0,
\qquad D(e_n)=e_n-(n+1)e_{n+1},\quad \epsilon(e_n)=\frac1{n!}.
$$

$D$ 对非零有限和保留其最小非零指标处的系数，故为单射。$\epsilon D=0$，且每个分母可整除某个阶乘，所以 $\epsilon$ 满射。模去 $\operatorname{im}D$，任一有限和可以沿关系 $e_n=(n+1)e_{n+1}$ 集中为 $a e_N$。若原和在 $\ker\epsilon$ 中，则 $a/N!=0$，故 $a=0$。这给出一阶自由分解，于是 $\operatorname{pd}_{\mathbb Z}\mathbb Q=1$。

## 练习

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ha-tor-1">

**练习 7.1**　分别在左右变量分解，计算 $\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/6,\mathbb Z/4)$，并写出两个算法中次数一的循环子群。

</div>

<div data-mb-exercise="ha-tor-2">

**练习 7.2**　设 $R=k[t]$，$N=R/(t^b)$。从 $0\to R\xrightarrow{\times t^a}R\to R/(t^a)\to0$ 的 Tor 长正合列，写出 $\operatorname{Tor}^R_1(R/(t^a),N)\to N$ 的像，并说明 $N$ 在 $b\ge1$ 时是否平坦。

</div>

<div data-mb-exercise="ha-tor-3">

**练习 7.3**　设 $m\ge2$。直接用 $\mathbb Z/m$ 的两项分解证明，若 $M$ 无挠，则 $\operatorname{Tor}^{\mathbb Z}_1(M,\mathbb Z/m)=0$。再选择一个使此群非零的 $M$，用第 7.3 节的判据判断 $\mathbb Z/m$ 的平坦性。

</div>

<div data-mb-exercise="ha-universal-coefficients-two-relations">

**练习 7.4**　取 $C_2=\mathbb Z c$、$C_1=\mathbb Z a\oplus\mathbb Z b$、$C_0=\mathbb Z g$，其余项为零。微分为 $d(c)=2b$、$d(a)=6g$、$d(b)=0$。令 $N=\mathbb Z/4$。计算 $H_*(C\otimes N)$ 与 $H^*(\operatorname{Hom}(C,N))$，并分别指出次数一中哪部分来自 Tor 或 Ext。

</div>

<div data-mb-exercise="ha-tor-dimension-divisible-torsion">

**练习 7.5**　用 $0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0$ 和例 7.2 求 $\mathbb Q/\mathbb Z$ 的平坦维数。对 $m\ge2$，逐次算出 $\operatorname{Tor}^{\mathbb Z}_j(\mathbb Z/m,\mathbb Q/\mathbb Z)$，包括 $j=0$。

</div>

<div data-mb-exercise="ha-tor-dimension-dual-numbers">

**练习 7.6**　设 $k$ 为域，$R=k[\epsilon]/(\epsilon^2)$。取 $R/(\epsilon)$ 为两个张量因子，求所有次数的 Tor，并判定该商模的平坦维数。

</div>
