# 第十三章　无界分解与导出逆极限

把投射替代的构造从最高次数向下推进，需要有一个最高次数可以开始。若各次数都可能非零，这个归纳便失去了起点。另一种会产生无界复形的运算是逆极限。即使每一层的复形都易于计算，逐层取上同调再取极限，也可能少看到由相容提升造成的一个群。下面分别建立可使用的无界替代与可数塔的两项极限公式。

## 13.1 无界替代所保证的性质

**定义 13.1（K-内射）**　设 $I$ 为阿贝尔范畴中的上链复形。若对每个无环复形 $A$，每个链映射 $A\to I$ 都零同伦，则称 $I$ 为 K-内射。移位保持无环，所以同样的结论对 $I$ 的所有移位成立。

第九章命题 9.3 的对偶证明只用到向 $I$ 的这条零同伦性质。具体地，若 $s:X\to Y$ 是拟同构且 $f:X\to I$，则 $f\pi:C(s)[-1]\to I$ 零同伦，其中 $\pi:C(s)[-1]\to X$ 取第二分量。对这个零同伦 $h$，用 $C(s)[-1]^n=Y^{n-1}\oplus X^n$ 写

$$
h^n(y,x)=a^{n-1}(y)+b^n(x).
$$

在第一分量上读零同伦方程，得到 $d_Ia=a d_Y$，所以 $a:Y\to I$ 是链映射。在第二分量上读该方程，得到 $f=-as+d_Ib+b d_X$，即 $-a$ 延拓了 $f$ 的同伦类。反之若 $a:Y\to I$ 满足 $as=d_Ib+b d_X$，则 $(y,x)\mapsto a(y)+b(x)$ 是从 $C(s)$ 到 $I$ 的链映射。它零同伦，限制回 $Y$ 便得 $a$ 零同伦。故前合成 $s$ 在 $\operatorname{Hom}_K(-,I)$ 上为双射。代入第九章的屋顶表示得 $\operatorname{Hom}_K(X,I)\cong\operatorname{Hom}_D(X,I)$。右端的内射替代可以在以下范畴中取得。

**外部输入定理 13.2（无界 K-内射替代）**　若 $\mathcal A$ 为 Grothendieck 阿贝尔范畴，则任一复形 $X$ 有拟同构 $X\to I$，它逐次为单态射，$I$ 逐次内射且是 K-内射。存在定理还可给出对 $X$ 自然的选择。这里的 Grothendieck 条件包括小余积、滤过余极限正合以及一个生成元。 [Stacks Project，Theorem 19.12.6，Tag 079P](https://stacks.math.columbia.edu/tag/079P)

任意两个 K-内射替代在同伦范畴中可通过全忠实性比较。事实上，每个对象等价于某个这样的替代，而两个 K-内射对象之间的导出态射已由链同伦类算出。故可把任一加性函子逐次作用在 K-内射模型上，得到它的右导出。在层论中，对固定小环化站点上的模层，模层范畴具有 Grothendieck 性质，因而可用此输入为普通全局截面定义无界右导出。计算有界下方时，有界下方的内射分解已足够。 [Stacks Project，Cohomology of unbounded complexes，§21.19](https://stacks.math.columbia.edu/tag/07A5)

在模范畴中也可以从源端替换无界复形。以下 $R$ 为交换含幺环。若从复形 $P$ 到任一无环复形的链映射都零同伦，称 $P$ 为 **K-投射**。为构造这种复形，可以按加入生成元的先后排序。称 $P$ **半自由**，若它有一个从 $P_{-1}=0$ 起的递增子复形序列 $P_j$，其并为 $P$。每步按分次模有分解 $P_j=P_{j-1}\oplus\bigoplus_e Re$，每个新生成元 $e$ 放在指定的次数，且 $d_Pe\in P_{j-1}$。最后这一条件使新生成元的微分可用前一步的数据定义。

**定理 13.3（无界复形的半自由替代）**　每个 $R$-模上链复形 $X$ 都有逐次满射的拟同构 $\varepsilon:P\to X$，其中 $P$ 半自由。每个半自由复形都是 K-投射和 K-平坦的。

**证明**　先对每个次数 $n$ 的每个闭元 $z\in Z^n(X)$，在 $P_0$ 中放一个 $n$ 次自由生成元 $e_z$，取 $de_z=0$，送到 $z$。再对每个 $x\in X^n$，在 $P_1$ 中加入 $n$ 次生成元 $u_x$，置 $du_x=e_{d_Xx}$ 并令 $\varepsilon(u_x)=x$。这给出了逐次满射，且每个上同调类已有闭代表的原像。

从 $P_j$ 到 $P_{j+1}$，对每个 $j\ge1$、每个 $z\in Z^n(P_j)$ 及每个满足 $\varepsilon_j(z)=d_Xx$ 的 $x\in X^{n-1}$，加入 $n-1$ 次生成元 $v_{z,x}$，令 $dv_{z,x}=z$、$\varepsilon_{j+1}(v_{z,x})=x$。由于 $z$ 闭，新微分平方为零，指定的像也与微分相容。取并得到 $P$。若一个闭元 $z\in P$ 的像是边界，那么可取 $j\ge1$ 使 $z$ 已在 $P_j$ 中闭，便在下一层成为边界。因此 $H^n(\varepsilon)$ 单射，而 $P_0$ 中的闭代表已保证满射。

给半自由复形 $P$ 到无环复形 $A$ 的链映射 $g$，沿 $P_j$ 归纳构造次数 $-1$ 的同伦 $h$。设 $h$ 已在 $P_{j-1}$ 上满足 $g=d_Ah+hd_P$。对新生成元 $e$，有

$$
d_A\bigl(g(e)-h(d_Pe)\bigr)=g(d_Pe)-d_Ah(d_Pe)=0,
$$

因为 $d_Pe$ 已在旧层且 $d_P^2e=0$。由 $A$ 无环，取 $h(e)$ 使 $d_Ah(e)=g(e)-h(d_Pe)$，再线性延拓。各层的同伦相容，因而在 $P$ 上给出零同伦，证明 K-投射性。

每一层的短正合列 $0\to P_{j-1}\to P_j\to P_j/P_{j-1}\to0$ 逐次分裂，商复形是一族移位的 $R[0]$ 的直和。与无环复形 $A$ 作张量后仍有短正合列，右端是一族 $A$ 的移位的直和，故无环。由长正合列归纳得 $P_j\otimes_R A$ 无环。张量复形按直和总化，$P\otimes_R A$ 是这些复形的并，其中每个闭元都已在某一层闭且是边界。这证明 K-平坦性。证毕。

给 $X$ 选这样的 $P$，就能用 $\underline{\operatorname{Hom}}_R(P,Y)$ 计算无界的 $\mathbf R\underline{\operatorname{Hom}}_R(X,Y)$。若 $A$ 无环，用第 11.1 节的上同调公式，有

$$
H^n\underline{\operatorname{Hom}}_R(P,A)
=\operatorname{Hom}_{K(R)}(P,A[n])=0 .
$$

对拟同构 $s:Y\to Y'$，内部 Hom 逐分量与取锥相容。具体地，$\underline{\operatorname{Hom}}_R(P,C(s))$ 的第二分量是 $\underline{\operatorname{Hom}}_R(P,Y)[1]$，其微分恰带移位的负号。因此 $\underline{\operatorname{Hom}}_R(P,s)$ 的锥无环。特别地，若 $P'\to X$ 是另一份 K-投射替代，可用 $\operatorname{Hom}_{K(R)}(P,P')\to\operatorname{Hom}_{K(R)}(P,X)$ 的双射选比较映射。交换 $P,P'$ 可得反向比较，两个复合与各自的恒等映射在同伦范畴中有相同的像，所以互为同伦逆。若同时选取逐次内射的 K-内射替代 $Y\to I$，则

$$
\underline{\operatorname{Hom}}_R(P,Y)
\longrightarrow \underline{\operatorname{Hom}}_R(P,I)
\longleftarrow \underline{\operatorname{Hom}}_R(X,I)
$$

左箭头是刚证明的拟同构，右箭头用 K-内射性在每个移位上检验，也是拟同构。两种替代因此给出同一个导出 Hom。

**算例（无上下界的复形）。** 令 $R=k[\epsilon]/(\epsilon^2)$，$k=R/(\epsilon)$，并令 $X^j=k$ 对所有 $j\in\mathbb Z$ 成立，取零微分。设 $Q$ 是 $k[0]$ 的自由分解，次数 $i\le0$ 各放一份 $R$，相邻非零项之间的微分乘 $\epsilon$，零次用商映射增广。相邻微分的核与像均为 $\epsilon R$，故 $Q\to k[0]$ 为拟同构。令

$$
P=\bigoplus_{j\in\mathbb Z} Q[-j] .
$$

每份 $Q[-j]$ 的最高次数为 $j$。先放入所有最高次数的生成元，再逐层放入比各自最高次数低一步、两步以及更低的生成元。微分总指向已加入的层，故 $P$ 半自由。直和逐坐标保持正合，所以 $P\to X$ 是拟同构。对目标 $k[0]$，内部 Hom 的第 $n$ 次是 $\operatorname{Hom}_R(P^{-n},k)$。其中 $P^{-n}$ 由所有 $j\ge -n$ 的移位各贡献一份 $R$，微分中的 $\epsilon$ 在 $k$ 上作用为零。于是

$$
H^n\mathbf R\underline{\operatorname{Hom}}_R(X,k[0])
\cong\prod_{j\ge -n} k
\qquad(n\in\mathbb Z).
$$

乘积来自对自由直和逐个指定泛函。普通复形 $\underline{\operatorname{Hom}}_R(X,k[0])$ 每次只有一份 $k$。

无界导出张量可通过两侧 K-平坦替代的张量计算。K-平坦复形之间的拟同构在与另一份 K-平坦复形张量以后仍为拟同构。比较两份替代 $P,P'\to X$ 时，可取它们的逐次拉回再作 K-平坦替代。拉回到两边的箭头均逐次满射，核分别是 $P'\to X$、$P\to X$ 的核，它们因第三章的长正合列而无环。于是得到一份 K-平坦共同细化，并且任一导出屋顶也可先把中间对象换成这种替代。第九章的共同细化关系和第十一章的锥比较一起说明所得张量在导出范畴中独立于代表。对单侧保持 K-平坦的计算，另一侧可以直接用原复形。

逐项自由这一条件在无界时有一个具体边界。令 $R=k[\epsilon]/(\epsilon^2)$，取每个次数都等于 $R$，每个微分都为乘 $\epsilon$ 的双向无限复形 $P$。它无环，因为相邻微分的核与像都是 $\epsilon R$。若它 K-平坦，则取 $Q\to k$ 的 K-平坦替代，$P\otimes_RQ$ 因 $Q$ 的性质无环，且 $P\otimes_RQ\to P\otimes_R k$ 因 $P$ 的性质为拟同构。可是后者复形每一项为 $k$ 且微分全零，矛盾。这给出逐项自由但非 K-平坦的无界例子。

同一个 $P$ 逐项内射。令 $\lambda:R\to k$ 取 $\epsilon$ 的系数。$R\to\operatorname{Hom}_k(R,k)$ 送 $x$ 到 $r\mapsto\lambda(rx)$，在基 $1,\epsilon$ 上的配对矩阵为 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$，故为同构，且与左 $R$-作用相容。后一个模内射，因为在 $1$ 上取值将从任意 $R$-模到它的同态对应到 $k$-线性泛函，而泛函可以沿向量空间包含延拓。若 $P$ 为 K-内射或 K-投射，无环 $P$ 的恒等态射应零同伦。每个同伦分量都是 $R$ 的自同态，$dh+hd$ 每一项的像均在 $\epsilon R$ 中，恒等态射却将 $1$ 送到 $1$，故这样的同伦不存在。

## 13.2 可数逆系统的两项计算

在 $R$-模中取塔 $A_0\xleftarrow{u_0}A_1\xleftarrow{u_1}A_2\leftarrow\cdots$。记 $u_{n,k}:A_k\to A_n$ 为转移映射的复合，$u_{n,n}=1$。定义

$$
\Delta_A:\prod_{n\ge0}A_n\longrightarrow\prod_{n\ge0}A_n,\qquad
(\Delta_A(a))_n=a_n-u_na_{n+1}.
$$

$\ker\Delta_A$ 是相容元构成的模，正是 $\varprojlim A_n$。直积在模范畴中正合：核逐坐标取，逐坐标的满射可逐个选原像，因而乘积仍满。对塔的短正合列 $0\to A'\to A\to A''\to0$，先对其各项取直积，再以 $\Delta_{A'},\Delta_A,\Delta_{A''}$ 作竖直箭头。塔态射与相邻转移交换，故所得图交换。蛇引理的核项、余核项给出自然六项正合列，其中两个函子为

$$
T^0(A)=\ker\Delta_A,\qquad T^1(A)=\operatorname{coker}\Delta_A,\qquad
T^i(A)=0\quad(i>1).
$$

**命题 13.4（模塔的逆极限导出）**　设 $A$ 是可数模塔。上式自然计算 $R^i\varprojlim A$。

**证明**　塔范畴中的核和余核逐项计算，对每个 $n$ 的取值函子正合。它的右伴随将模 $I$ 送到阶梯塔，在次数 $j\ge n$ 为 $I$，转移为恒等，在 $j<n$ 为零。一个到阶梯塔的态射由 $A_n\to I$ 唯一决定，在更高项沿 $u_{n,j}$ 复合即可。于是当 $I$ 内射时这个阶梯塔内射。

对每个 $A_n$ 选一个到内射模 $I_n$ 的单射，将对应阶梯塔取直积，每一项都从与自身编号相同的坐标检出 $A_n$，所以得到塔的单射。内射塔的积仍内射，故塔范畴有足够多内射对象。这个直积塔的转移是坐标投影，均为满射。任何内射塔是这种直积塔的直和项，所以其转移也是满射。

若一个塔的转移均为满射，给定 $(b_n)_n$ 后任取 $a_0$，再选 $a_{n+1}$ 使 $u_n a_{n+1}=a_n-b_n$，即得到 $\Delta_A(a)=b$。所以 $T^1$ 在内射塔上为零。第五章定理 5.4 的比较判据给出 $T^i\cong R^i\varprojlim$。证毕。

## 13.3 Mittag–Leffler 条件与非零例子

若对每个 $n$，下降的像链 $\operatorname{im}(u_{n,k})$ 在 $k$ 足够大时稳定，称该塔满足 Mittag–Leffler 条件。

**命题 13.5**　满足 Mittag–Leffler 条件的可数模塔满足 $R^1\varprojlim A=0$。

**证明**　设 $A'_n$ 为稳定像。转移 $A'_{n+1}\to A'_n$ 满射。取足够大的 $k$ 使对 $n,n+1$ 的像同时稳定，则 $A'_n$ 的元素可由 $A_k$ 提升，再送到 $A'_{n+1}$ 得到原像。由命题 13.4 的证明，$T^1(A')=0$。商塔 $B_n=A_n/A'_n$ 满足对每个 $n$ 足够远的复合 $B_k\to B_n$ 为零。给定 $b\in\prod B_n$，可令

$$
x_n=\sum_{k\ge n}u_{n,k}(b_k).
$$

这里对每个 $n$ 实为有限和，消去相邻项得到 $x_n-u_nx_{n+1}=b_n$。所以 $T^1(B)=0$。对 $0\to A'\to A\to B\to0$ 的长正合列应用这两个消失结论，得到 $T^1(A)=0$。证毕。

取整数塔 $A_n=\mathbb Z$，转移均乘二。相容序列的首项必须被所有 $2^n$ 整除，故极限为零。设 $\mathbb Z_2=\varprojlim_n\mathbb Z/2^n$，用约化嵌入 $\mathbb Z\subset\mathbb Z_2$。对 $b=(b_n)$ 取

$$
S(b)=\sum_{n\ge0}2^n b_n\in\mathbb Z_2.
$$

该和在每个模 $2^k$ 的坐标上是有限和。$S(\Delta a)=a_0$，因为截断和的剩余项为 $-2^{n+1}a_{n+1}$。每个二进整数可逐位选择 $b_n\in\{0,1\}$ 得到，故 $S$ 满射。若 $S(b)$ 恰为整数 $t$，则

$$
a_n=\frac{t-\sum_{k<n}2^k b_k}{2^n}
$$

为整数，并满足 $a_n-2a_{n+1}=b_n$。因此 $R^1\varprojlim A\cong\mathbb Z_2/\mathbb Z$。例如二进和 $\sum_{j\ge0}2^{2j}$ 的三倍为 $-1$，因为在模任意 $2^k$ 的坐标上可对有限几何和求值。它在该商中非零。

## 13.4 复形塔的 Milnor 正合列

现令 $X=(X_0^\bullet\leftarrow X_1^\bullet\leftarrow\cdots)$ 为模复形塔，对逐次逆极限取右导出。塔范畴是 Grothendieck 阿贝尔范畴。滤过余极限逐项正合。生成元可取以下塔的直和：对每个 $n$，在指标 $0$ 到 $n$ 取 $R$、转移为恒等，在 $n$ 以上取零。从这个塔出发的态射由目标塔在第 $n$ 项中一个元素决定，故这些对象的直和检测态射。于是定理 13.2 适用。

**定理 13.6（复形塔的两项模型）**　在导出范畴中，

$$
\mathbf R\varprojlim X\cong\operatorname{Cone}\left(
\prod_{n\ge0} X_n^\bullet\xrightarrow{\Delta}\prod_{n\ge0} X_n^\bullet
\right)[-1].
$$

尤其有自然短正合列

$$
0\to R^1\varprojlim H^{j-1}(X_n)
\longrightarrow H^j(\mathbf R\varprojlim X)
\longrightarrow\varprojlim H^j(X_n)\to0.
$$

**证明**　将塔看成塔范畴中的复形，用 $X\to I$ 作逐次内射的 K-内射替代。对每个复形次数，$I$ 的对应模塔内射，故 $\Delta$ 满射，核是该次逆极限。写 $E=\prod I_n^\bullet$。锥移位在次数 $j$ 的分量为 $E^{j-1}\oplus E^j$，微分为

$$
(y,x)\longmapsto(-dy-\Delta x,dx).
$$

核复形经 $x\mapsto(0,x)$ 进入锥的移位。取商后将第二分量的 $x$ 换成 $\Delta x$，这个变换良定义且是同构，因为各次 $\Delta$ 满且所除子复形正是第二分量的核。商微分变成 $(y,x')\mapsto(-dy-x',dx')$，就是 $C(1_E)[-1]$ 的微分。由第三章的收缩公式，商可缩。于是核到锥的移位为拟同构，而核复形 $\varprojlim I$ 计算 $\mathbf R\varprojlim X$。

直积正合，故 $\prod X_n\to\prod I_n$ 为拟同构，且与 $\Delta$ 交换。锥之间的映射处在第三章的锥短正合列的交换图中，两个端项均为拟同构。对两条同调长正合列，将锥的 $n$ 次同调分别写成前一个连接态射的余核与后一个连接态射的核之间的短正合列。端项的拟同构给出这两个余核、核处的同构，短五引理给出锥的 $n$ 次同调同构。

最后对原来的 $E=\prod X_n^\bullet$ 考虑逐次分裂列

$$
0\to E[-1]\longrightarrow C(\Delta)[-1]\longrightarrow E\to0.
$$

将 $E^j$ 的循环 $x$ 提升为 $(0,x)$，其微分为 $(-\Delta x,0)$。因此在 $H^{j+1}(E[-1])=H^j(E)$ 中的连接像是 $-\Delta[x]$。由长正合列，在 $H^j(C(\Delta)[-1])$ 处得到以 $\operatorname{coker}(-\Delta:H^{j-1}(E)\to H^{j-1}(E))$ 与 $\ker(-\Delta:H^j(E)\to H^j(E))$ 为两端的短正合列。模的直积同调等于同调的直积，因为循环逐坐标判定，属于边界的坐标可以逐个选原像。于是两个算子在同调上都是相应塔的 $\Delta$ 乘整体负号；取核与余核后由命题 13.4 得所示两端。所有比较与塔态射相容，故短正合列自然。证毕。

这个公式适合逐次处理截断塔。若 $H^{j-1}(X_n)$ 满足 Mittag–Leffler 条件，则 $H^j(\mathbf R\varprojlim X)$ 与各层 $H^j$ 的逆极限自然同构。整数乘二塔说明缺少这个条件时，低一个次数的相容性信息可以在当前次数留下非零对象。

若每个次数的模塔 $X_n^j$ 都满足 Mittag–Leffler 条件，命题 13.5 使 $\Delta$ 在每个次数满射。此时证明中从核到移位锥的比较可直接用于原塔，逐次逆极限就计算导出逆极限。另一个常用情形是从任意模复形 $X$ 取 $X_n=\tau_{\ge -n}X$。自然商映射 $X_{n+1}\to X_n$ 构成塔，$X\to X_n$ 相容。固定 $j$，$H^j(X_n)$ 最终稳定为 $H^j(X)$，而低一度的塔也满足 Mittag–Leffler 条件。故由 Milnor 正合列，$X$ 经第二分量进入移位锥所得的比较在每个次数的上同调上为同构，即 $X\simeq\mathbf R\varprojlim_n\tau_{\ge -n}X$。

**例 13.1（逐次取极限与先换复形）**　令 $X_n$ 在次数 $-1,0$ 各为 $\mathbb Z$，微分乘 $2^n$。转移 $X_{n+1}\to X_n$ 在 $-1$ 次乘二，在零次为恒等，因 $2^n\cdot2=2^{n+1}$ 而与微分交换。逐次取逆极限时，$-1$ 次是整数乘二塔的极限 $0$，零次是恒等塔的极限 $\mathbb Z$。

从每层的上同调计算，$H^{-1}(X_n)=0$，$H^0(X_n)=\mathbb Z/2^n$。后者的转移是约化，故 $R^1\varprojlim H^0(X_n)=0$。定理 13.6 给出 $\mathbf R\varprojlim X$ 只在次数零有上同调，值为 $\mathbb Z_2$。将逐次极限送到锥的第二分量，在零次同调上映为 $\mathbb Z\to\mathbb Z_2$，把整数送到各项模 $2^n$ 的约化序列。它的像不含第 13.3 节的 $-1/3$，因此这一比较不是拟同构。此例分别使用了对象塔的转移与上同调塔的转移，它们的满射性质在次数 $-1$ 上不同。

## 练习

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ha-unbounded-1">

**练习 13.1**　取塔 $A_n=\mathbb Z/2^{n+1}$，转移为约化。求它的逆极限及第一次导出逆极限，并与同章的整数乘二塔比较。

</div>

<div data-mb-exercise="ha-unbounded-2">

**练习 13.2**　设 $A_n=B$，每个转移都是零，其中 $B$ 为任一非零模。直接写出 $\Delta$，计算 $R^i\varprojlim A$。检验这条塔满足哪一个像稳定条件。

</div>

<div data-mb-exercise="ha-unbounded-3">

**练习 13.3**　把整数乘二塔的每个 $\mathbb Z$ 放在复形次数零。用定理 13.6 求其导出逆极限的全部上同调。

</div>

<div data-mb-exercise="ha-semifree-unbounded-hom">

**练习 13.4**　令 $\ell$ 为素数，上链复形 $X$ 在每个整数次数都有一份 $\mathbb Z/\ell$，微分为零。用 $\mathbb Z\xrightarrow{\ell}\mathbb Z$ 的移位直和构造 $X$ 的半自由替代，计算 $\mathbf R\underline{\operatorname{Hom}}_{\mathbb Z}(X,(\mathbb Z/\ell)[0])$ 的各次上同调。

</div>
