# 第六章　相对同调与切除

相对同调以空间的奇异链群对子空间的奇异链群取商，描述相对于给定子空间的闭链及边界。为证明切除及 Mayer–Vietoris 序列，本章构造重心细分链映射及其与恒等链映射之间的链同伦，使链的计算可限制在开覆盖各成员内。

## 6.1 相对链与连接同态

给定子空间 $A\subseteq X$，包含映射诱导 $C_n(A)\subseteq C_n(X)$，因为 $A$ 中的奇异单纯形正是 $X$ 中像包含于 $A$ 的那些单纯形。在各次数取商群

$$
C_n(X,A)=C_n(X)/C_n(A).
$$

边界算子将 $C_n(A)$ 到 $C_{n-1}(A)$，故在商上诱导边界。其同调记作 $H_n(X,A)$。相对闭链可由 $\partial c\in C_{n-1}(A)$ 的链 $c\in C_n(X)$ 代表。映射对 $f:(X,A)\to(Y,B)$ 是满足 $f(A)\subseteq B$ 的连续映射，因而对商复形诱导链映射。

**命题 6.1（链复形短正合列的连接同态）**　设链复形有逐次数短正合列

$$
0\longrightarrow L_\bullet\xrightarrow{i}M_\bullet\xrightarrow{p}N_\bullet\longrightarrow0.
$$

有自然的长正合列

$$
\cdots\longrightarrow H_n(L)\xrightarrow{i_*}H_n(M)
\xrightarrow{p_*}H_n(N)\xrightarrow{\partial_*}H_{n-1}(L)\longrightarrow\cdots.
$$

**证明**　对闭链 $z\in N_n$ 选提升 $b\in M_n$，因为 $p(db)=dz=0$，存在唯一 $a\in L_{n-1}$ 使 $i(a)=db$。由 $i(da)=d^2b=0$ 和 $i$ 单射，$a$ 是闭链。若改取另一提升，其与 $b$ 之差为 $i(l)$，使 $a$ 仅改变一个边界 $dl$。若把 $z$ 改成 $z+dy$，提升可取 $b+d\tilde y$，不改变 $db$。这定义 $\partial_*[z]=[a]$，并且对于短正合列之间的链映射，所选提升的像仍为相应链的提升，故连接同态自然。

依次验证三个位置的正合性。若 $b$ 为闭链，$\partial_*p_*[b]=0$；若 $\partial_*[z]=0$，写 $a=dl$，则 $b-i(l)$ 闭且提升 $z$。若 $i_*[a]=0$，写 $i(a)=db$，则 $p(b)$ 闭且 $\partial_*[p(b)]=[a]$；反方向由 $i(a)=db$ 即得。若 $p_*[b]=0$，写 $p(b)=dy$ 并选 $y$ 的提升 $\tilde y$，则 $b-d\tilde y=i(a)$ 且 $a$ 闭；反方向由 $pi=0$ 即得。由此得到长序列中每个次数处的正合性。

对 $C_\bullet(A)\hookrightarrow C_\bullet(X)\twoheadrightarrow C_\bullet(X,A)$ 应用命题，便得到空间对的长正合列。其中 $\partial_*[c]=[\partial c]$。例如区间的一条从 $0$ 到 $1$ 的路径是相对 $\{0,1\}$ 的闭链。它的连接像为 $[1]-[0]$，即两个端点对应的零次同调类之差。

若两个映射对之间有同伦 $H$，且 $H(A\times I)\subseteq B$，第 5.3 节的棱柱同态将 $C_n(A)$ 送进 $C_{n+1}(B)$。因此它下降到相对链复形，给出相对链映射的链同伦。于是相对同调对这种映射对的同伦不变。

## 6.2 小链与重心细分

对开覆盖 $\mathcal U$，令 $C_*^{\mathcal U}(X)$ 是由像包含在某个覆盖成员中的奇异单纯形生成的子复形。为证明小链子复形诱导同调同构，构造减小参数单纯形直径且与恒等映射链同伦的细分算子。

给定凸集中的一点 $b$，可构造奇异单纯形 $\tau$ 以 $b$ 为第一顶点的锥。将 $b$ 置于首顶点，参数 $(t_0,\ldots,t_{k+1})$ 在 $t_0<1$ 时送到

$$
t_0 b+(1-t_0)\tau\!\left(\frac{t_1}{1-t_0},\ldots,\frac{t_{k+1}}{1-t_0}\right),
$$

而在 $t_0=1$ 时送到 $b$。由于 $\tau$ 的像紧且有界，该公式在 $t_0=1$ 处连续。记作 $b*\tau$（本节此记号表示锥，不表示路径拼接）。在增广复形中约定 $b*1$ 为零维单纯形 $b$。删去第一顶点得 $\tau$，其余面是对 $\partial\tau$ 的锥且符号反向，故

$$
\partial(b*c)=c-b*(\partial c).
$$

令 $\iota_n$ 为 $\Delta^n$ 上的恒等单纯形。在零次取 $\mathrm{Sd}(\iota_0)=\iota_0$。已给定低次细分时，取 $\Delta^n$ 的重心 $b_n$，定义

$$
\mathrm{Sd}(\iota_n)=b_n*\mathrm{Sd}(\partial\iota_n),\qquad
\mathrm{Sd}(\sigma)=\sigma_\#\mathrm{Sd}(\iota_n).
$$

由锥公式和低次的 $\partial\mathrm{Sd}=\mathrm{Sd}\partial$，有 $\partial\mathrm{Sd}(\iota_n)=\mathrm{Sd}(\partial\iota_n)$，再与任意 $\sigma$ 复合即可验证链映射性质。在此递推中每个细单纯形的顶点为一列按包含关系排列的非空面的重心。若 $F\subsetneq G$ 为两个面，则两重心之差可写成

$$
b_G-b_F=\frac{|G\setminus F|}{|G|}(b_{G\setminus F}-b_F).
$$

右侧括号中的两个点均在原单纯形中，距离不超过原直径，系数不超过 $n/(n+1)$。故细分单纯形的直径不超过原单纯形直径乘以此系数。迭代时每个细分单纯形的参数映射为仿射映射，重心由顶点平均给出，同一估计适用于每一步。

还可在每张 $\Delta^n$ 上递推构造一个链同伦 $D$，使

$$
\partial D+D\partial=\mathrm{Sd}-1.
$$

取 $D_0=0$。已给定低次 $D$ 时，链 $\mathrm{Sd}(\iota_n)-\iota_n-D(\partial\iota_n)$ 是闭链，因为取边界并利用更低次数的链同伦等式后，仅余 $D(\partial^2\iota_n)=0$。取以重心为首顶点的锥，定义 $D(\iota_n)$，由锥公式可得所需边界恒等式，再设 $D(\sigma)=\sigma_\#D(\iota_n)$。此构造与 $\mathrm{Sd}$ 均将每个奇异单纯形映为由像包含于原单纯形像内的单纯形组成的有限链。迭代的同伦由 $\sum_{j=0}^{k-1}D\mathrm{Sd}^{\,j}$ 给出。

以下在单位区间上显式计算细分链及链同伦。令 $b=1/2$，用 $[u,v]$ 记从 $u$ 到 $v$ 的仿射奇异边。因为 $\partial[0,1]=[1]-[0]$，上述约定给出

$$
\mathrm{Sd}[0,1]=[b,1]-[b,0],\qquad
D[0,1]=[b,b,1]-[b,b,0]-[b,0,1].
$$

这里 $[b,b,1]$ 等是以给出的三点为顶点的仿射奇异三角形，允许重复顶点。依次计算三个奇异三角形的边界，

$$
\begin{aligned}
\partial D[0,1]
&=([b,1]-[b,1]+[b,b])
-([b,0]-[b,0]+[b,b])\\
&\quad-([0,1]-[b,1]+[b,0])\\
&=[b,1]-[b,0]-[0,1].
\end{aligned}
$$

上式直接验证一维情况下的链同伦等式，并表明含重复顶点的项在取边界后相应抵消。

**命题 6.2（小链计算）**　包含 $C_*^{\mathcal U}(X)\hookrightarrow C_*(X)$ 诱导同调同构。对于子空间 $A$，取 $\mathcal U$ 在 $A$ 上的限制，则相对小链商复形到 $C_*(X,A)$ 也诱导同调同构。

**证明**　每条链仅由有限多个奇异单纯形组成。在每张参数单纯形上用引理 2.4 作用于拉回的开覆盖，再用上面的直径估计，可知对某个充分大的 $k$，$\mathrm{Sd}^{\,k}$ 后所得各单纯形的像均包含于某个覆盖成员。置 $D^{(k)}=\sum_{j=0}^{k-1}D\mathrm{Sd}^{\,j}$。求和并消去中间项 $\mathrm{Sd}^{\,j}$，给出

$$
\mathrm{Sd}^{\,k}z-z=\partial D^{(k)}z+D^{(k)}\partial z.
$$

相对闭链 $z$ 满足 $\partial z\in C_*(A)$。$D^{(k)}\partial z$ 仍在 $C_*(A)$，因为细分与锥同伦的项都落在原单纯形的像内。故在相对商中，左边是 $\partial D^{(k)}z$。同时 $\partial\mathrm{Sd}^{\,k}z=\mathrm{Sd}^{\,k}\partial z$ 在 $A$ 中且已是小链，因此细分代表来自相对小链。故诱导同态为满射。

若一个相对小闭链 $z$ 在大复形中表示零，可写为 $z=\partial b+a$，其中 $a\in C_*(A)$。同时细分 $b,a$，使二者均为小链，则

$$
\mathrm{Sd}^{\,k}z=\partial\mathrm{Sd}^{\,k}b+\mathrm{Sd}^{\,k}a
$$

为相对小链复形中的边界。因 $z$ 已为小链，所有 $D\mathrm{Sd}^{\,j}z$ 都落在 $z$ 中相应单纯形所在的覆盖成员内；对 $\partial z$ 的项同时还保留在 $A$ 中。由此，上述等式 $\mathrm{Sd}^{\,k}z-z=\partial D^{(k)}z+D^{(k)}\partial z$ 表明两者在相对小链复形中同调，故 $z$ 为相对小链复形中的边界。取 $A=\varnothing$ 得普通版本。

## 6.3 切除与 Mayer–Vietoris

**定理 6.3（切除）**　设 $U\subseteq A\subseteq X$ 且 $\overline U\subseteq\operatorname{int}_X A$。包含

$$
(X\setminus U,A\setminus U)\hookrightarrow(X,A)
$$

诱导全部相对同调群的同构。

**证明**　令 $O=X\setminus\overline U$、$V=\operatorname{int}_X A$。由假设它们是 $X$ 的开覆盖。对子空间 $A$ 的小链复形取商后，落在 $V$ 中的生成元均映为零，所以相对小链复形等于 $C_*(O)/C_*(O\cap A)$。对 $X\setminus U$，用同一开覆盖的限制，$O$ 不变，另一开集变为 $V\setminus U$，仍在 $A\setminus U$ 内。该空间对的相对小链复形也等于 $C_*(O)/C_*(O\cap A)$。逐个生成元比较可知：两个相对小链群中保留的生成元均为像包含于 $O$ 但不完全包含于 $O\cap A$ 的单纯形，微分都用同一取面公式，落在 $A$ 内的面取为零。故包含在相对小链上给出恒等。由命题 6.2 得所求。

**相对同调的商空间计算。** 设 $A$ 为非空闭子空间，且是某个开邻域 $N$ 的强变形收缩核。商映射 $q:(X,A)\to(X/A,*)$ 诱导 $H_n(X,A)\cong\widetilde H_n(X/A)$。首先，$N$ 中的收缩固定 $A$，故下降为 $q(N)$ 到压缩点的收缩；连续性用 $q|_N$ 的商性质及引理 1.3。$N$ 是饱和开集，故 $q(N)$ 开，压缩点又因 $A$ 闭而闭。由空间对长正合列的自然比较，可将 $(X,A)$ 换成 $(X,N)$，把 $(X/A,*)$ 换成 $(X/A,q(N))$。分别切除 $A$ 和压缩点后，两空间对同胚，因为商映射在开补集上是双射的商映射。由切除，原比较也为同构。最后，非空带基点空间相对于基点的同调自然同构于其约化同调。圆盘与它的边界适用此判据，取圆盘内靠近边界的环状开邻域，以径向同伦强变形收缩到边界。

若 $X=U\cup V$ 是两开集的并，可将小链表示为分别位于两个开集中的链之和。具体地，有短正合列

$$
0\longrightarrow C_*(U\cap V)
\xrightarrow{c\mapsto(c,-c)}C_*(U)\oplus C_*(V)
\xrightarrow{(u,v)\mapsto u+v}C_*^{\{U,V\}}(X)
\longrightarrow 0.
$$

末映射为满射，因为每个小单纯形的像包含于某个开集。若 $u+v=0$，只有像同时包含于两个开集的基单纯形才可能抵消，故中间映射的核为首映射的像。应用命题 6.1 与小链同构，得 **Mayer–Vietoris 长正合列**

$$
\cdots\to H_n(U\cap V)\to H_n(U)\oplus H_n(V)\to H_n(X)
\xrightarrow{\partial_*}H_{n-1}(U\cap V)\to\cdots.
$$

连接同态可在链层面描述如下：先将闭链替换为与之同调的小闭链 $u+v$，再取 $\partial u$，因为 $\partial u=-\partial v$ 确保其各项的像包含于交集。若取增广复形，$-1$ 次仍由 $\mathbb Z\xrightarrow{(1,-1)}\mathbb Z^2\xrightarrow{+}\mathbb Z$ 正合，故约化同调也有对应版本。

对 $S^n$，$n\ge 1$，以去掉南极与去掉北极的两开集覆盖。两个开集分别同胚于 $\mathbb R^n$，故约化同调为零。交集的点可表示为 $(x,t)\in S^n$、$-1<t<1$，其中 $x\in\mathbb R^n$，于是

$$
(x,t)\longmapsto\left(x/\|x\|,t\right)
$$

给出交集到 $S^{n-1}\times(-1,1)$ 的同胚，逆为 $(y,t)\mapsto(\sqrt{1-t^2}\,y,t)$。令 $t$ 线性变为零，给出交集到赤道的强变形收缩。长正合列给出

$$
\widetilde H_k(S^n)\cong \widetilde H_{k-1}(S^{n-1}).
$$

由 $S^0$ 的两个点以及命题 5.2，归纳得 $\widetilde H_k(S^n)$ 在 $k=n$ 时为 $\mathbb Z$，在其余次数为零。该递推将球面的约化同调归约为低一维球面的约化同调，为胞腔同调的计算提供基础。

由此还可计算 $\mathbb R^n$ 在原点的局部同调。设 $n\ge1$，在空间对 $(\mathbb R^n,\mathbb R^n\setminus\{0\})$ 中取 $U=\{x:\|x\|>1\}$，其闭包仍在 $\mathbb R^n\setminus\{0\}$ 内。切除后得到 $(D^n,D^n\setminus\{0\})$。圆盘可缩，去掉原点后可沿径向强变形收缩到 $S^{n-1}$。当 $k\ge1$，约化空间对长正合列中的两侧圆盘项都为零，因而连接同态给出

$$
H_k(\mathbb R^n,\mathbb R^n\setminus\{0\})
\cong \widetilde H_{k-1}(S^{n-1}).
$$

$k=0$ 时去掉原点后的空间仍非空，包含映射诱导零次同调上的满射，因此相对群为零。唯一的非零局部群在次数 $n$ 上为 $\mathbb Z$。局部定向由连接同态下对应有向小球面顶次同调生成元的局部同调生成元确定。

## 6.4 悬挂同构与映射的度数

取非空有限 CW 复形 $X$。将 $X\times[-1,1]$ 的两端分别识别为顶点 $s_-,s_+$，得到非约化悬挂 $SX$。这是紧 Hausdorff 空间。原乘积空间为紧 Hausdorff 空间，两个被压缩的端面互不相交且闭，任两个等价类可取互不相交且饱和的开邻域。取 $U=SX\setminus\{s_-\}$、$V=SX\setminus\{s_+\}$。在每个开集中可将高度参数线性同伦至保留的悬挂顶点，故二者均可缩。交集同胚于 $X\times(-1,1)$，沿高度方向强变形收缩至赤道 $X$。对有序覆盖 $(U,V)$ 取约化 Mayer–Vietoris 列，便有连接同构

$$
\partial_X:\widetilde H_{k+1}(SX;\mathbb Z)\xrightarrow{\ \cong\ }\widetilde H_k(X;\mathbb Z)\qquad(k\ge0).
$$

它与连续映射 $f:X\to Y$ 相容。$Sf$ 在悬挂坐标上按 $(x,t)\mapsto(f(x),t)$ 定义，将各开覆盖成员映入对应成员，并在赤道上限制为 $f$。若 $u+v$ 是小闭链且两部分的单纯形像分别位于两个开覆盖成员中，连接态射由 $\partial u$ 给出。取 $Sf$ 诱导的链映射后所得链满足 $\partial((Sf)_\#u)=(Sf)_\#(\partial u)$，这就是连接同构的自然性。

若给 $X$ 选定顶点 $x_0$，进一步将 $A=\{[x_0,t]:-1\le t\le1\}$ 在 $SX$ 中识别为一点，得到约化悬挂 $\Sigma X$。在 $SX$ 的胞腔分解中，两个顶点为零胞腔，$X$ 的每个开胞腔乘 $(-1,1)$ 给出维数增加一的开胞腔。特征圆盘为旧圆盘乘区间，侧面沿附着映射粘到较低维胞腔，上下底面分别粘到两个顶点。有限个圆盘与柱体给出的商拓扑就是悬挂拓扑。因此 $A$ 是由一条边和它的两端组成的子复形。将 $A$ 强变形收缩到其一个顶点，由同伦延拓性质把该收缩从 $\operatorname{id}_{SX}$ 延拓到 $SX$。同伦的末端映射在 $A$ 上为常值，故下降为 $s:\Sigma X\to SX$。若 $q:SX\to\Sigma X$ 为商映射，由此得到 $sq\simeq\operatorname{id}_{SX}$。将上述同伦与 $q$ 后复合，每个时刻都把 $A$ 送到一点，故沿 $q\times\operatorname{id}_I$ 下降，给出 $qs\simeq\operatorname{id}_{\Sigma X}$。

因此以 $\partial_X q_*^{-1}$ 也可把 $\widetilde H_{k+1}(\Sigma X)$ 识别为 $\widetilde H_k(X)$。商映射 $q$ 关于保基点映射的悬挂自然，故这个识别仍然自然。对 $f:S^k\to S^k$，取 $k\ge1$，$f_*$ 在顶次同调上是乘 $\deg f$。自然性给出 $(\Sigma f)_*$ 乘同一个整数，于是悬挂保持度数。第十一章将结合此自然性与悬挂在同伦群上的稳定范围，研究球面映射的度数。

## 练习

<div data-mb-exercise="relative-interval-ends">

**练习 6.1**　取 $A=\{0,1\}\subset I$，用空间对长正合列计算 $H_n(I,A)$，并指出 $H_1(I,A)$ 的一个生成元。

</div>

<div data-mb-exercise="relative-circle-mv">

**练习 6.2**　将圆表示成两段可缩开弧的并，设交叠有两个道路连通分支。写出约化 Mayer–Vietoris 列中计算 $H_1(S^1)$ 的部分，并说明与两个交叠分支的系数差对应的环路怎样构造。

</div>

[查看第六章解答](SOLUTIONS.md#第六章)
