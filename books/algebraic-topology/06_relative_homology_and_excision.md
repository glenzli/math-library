# 第六章　相对同调与切除

圆盘中的定向三角形有一条边界。若某几条边已经位于指定的子空间内，比较两个填法时可以把这些边当作已给定的数据。相对同调把这样的边界留在子空间中。另一方面，当一个单纯形同时跨过两块开集时，必须先做细分，才可能从这两块各自的链群重新组装它。分完后还要能由旧链和新链之间的边界关系，认出它们给出了同一个类。

## 6.1 相对链与连接同态

给定子空间 $A\subseteq X$，包含诱导 $C_n(A)\subseteq C_n(X)$，因为 $A$ 中的奇异单纯形正是 $X$ 中像包含于 $A$ 的那些单纯形。取逐次商

$$
C_n(X,A)=C_n(X)/C_n(A).
$$

边界送 $C_n(A)$ 到 $C_{n-1}(A)$，故在商上诱导边界。其同调记作 $H_n(X,A)$。相对闭链可由 $\partial c\in C_{n-1}(A)$ 的链 $c\in C_n(X)$ 代表。映射对 $f:(X,A)\to(Y,B)$ 是满足 $f(A)\subseteq B$ 的连续映射，因而对商复形诱导链映射。

**命题 6.1（链复形短正合列的连接同态）**　设链复形有逐次短正合列

$$
0\longrightarrow L_\bullet\xrightarrow{i}M_\bullet\xrightarrow{p}N_\bullet\longrightarrow0.
$$

有自然的长正合列

$$
\cdots\longrightarrow H_n(L)\xrightarrow{i_*}H_n(M)
\xrightarrow{p_*}H_n(N)\xrightarrow{\partial_*}H_{n-1}(L)\longrightarrow\cdots.
$$

**证明**　对闭链 $z\in N_n$ 选提升 $b\in M_n$，因为 $p(db)=dz=0$，存在唯一 $a\in L_{n-1}$ 使 $i(a)=db$。由 $i(da)=d^2b=0$ 和 $i$ 单射，$a$ 是闭链。另一提升与 $b$ 之差为 $i(l)$，只使 $a$ 改变一个边界 $dl$。若把 $z$ 改成 $z+dy$，提升可取 $b+d\tilde y$，不改变 $db$。这定义 $\partial_*[z]=[a]$，并且对短正合列间保持映射的链映射，可将所选提升直接映过去，故具有自然性。

检查三个位置。若 $b$ 为闭链，$\partial_*p_*[b]=0$；若 $\partial_*[z]=0$，写 $a=dl$，则 $b-i(l)$ 闭且提升 $z$。若 $i_*[a]=0$，写 $i(a)=db$，则 $p(b)$ 闭且 $\partial_*[p(b)]=[a]$；反方向由 $i(a)=db$ 即得。若 $p_*[b]=0$，写 $p(b)=dy$ 并选 $y$ 的提升 $\tilde y$，则 $b-d\tilde y=i(a)$ 且 $a$ 闭；反方向由 $pi=0$ 即得。这是所有次序上的正合性。

对 $C_\bullet(A)\hookrightarrow C_\bullet(X)\twoheadrightarrow C_\bullet(X,A)$ 应用命题，便得到空间对的长正合列。其中 $\partial_*[c]=[\partial c]$。例如区间的一条从 $0$ 到 $1$ 的路径是相对 $\{0,1\}$ 的闭链。它的连接像为 $[1]-[0]$，正是两端点在整体区间内可以相接这一事实留下的差。

若两个映射对之间有同伦 $H$，且 $H(A\times I)\subseteq B$，第 5.3 节的棱柱同态将 $C_n(A)$ 送进 $C_{n+1}(B)$。因此它下降到相对链复形，给出相对链映射的链同伦。于是相对同调对这种映射对的同伦不变。

## 6.2 小链与重心细分

对开覆盖 $\mathcal U$，令 $C_*^{\mathcal U}(X)$ 是由像包含在某个覆盖成员中的奇异单纯形生成的子复形。要使小链计算同调，需要细分运算既能缩小单纯形，又在链同伦下与原链一致。

给定凸集中的一点 $b$，可把奇异单纯形 $\tau$ 与 $b$ 锥化。把 $b$ 放在第一顶点，参数 $(t_0,\ldots,t_{k+1})$ 在 $t_0<1$ 时送到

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

由锥公式和低次的 $\partial\mathrm{Sd}=\mathrm{Sd}\partial$，有 $\partial\mathrm{Sd}(\iota_n)=\mathrm{Sd}(\partial\iota_n)$，然后后复合任意 $\sigma$ 得到链映射。这个递推中每个细单纯形的顶点都是一串嵌套非空面的重心。若 $F\subsetneq G$ 为两个面，则两重心之差可写成

$$
b_G-b_F=\frac{|G\setminus F|}{|G|}(b_{G\setminus F}-b_F).
$$

右边括号中两点都在原单纯形的凸包内，距离不超过原直径，前面的比值不超过 $n/(n+1)$。细单纯形的直径因此至多为原直径的该倍数。迭代时每个小单纯形上的参数映射为仿射映射，重心由顶点平均给出，同一估计适用于每一步。

还可在每张 $\Delta^n$ 上递推构造一个链同伦 $D$，使

$$
\partial D+D\partial=\mathrm{Sd}-1.
$$

取 $D_0=0$。已给定低次 $D$ 时，链 $\mathrm{Sd}(\iota_n)-\iota_n-D(\partial\iota_n)$ 是闭链，因为对它取边界并用低次的同伦等式，余下 $D(\partial^2\iota_n)=0$。将它向重心锥化定义 $D(\iota_n)$，由锥公式取得所需的边界，再设 $D(\sigma)=\sigma_\#D(\iota_n)$。这个构造和 $\mathrm{Sd}$ 一样都把每个单纯形送到仍位于其像内的有限链。迭代的同伦由 $\sum_{j=0}^{k-1}D\mathrm{Sd}^{\,j}$ 给出。

在单位区间上逐项看一次。令 $b=1/2$，用 $[u,v]$ 记从 $u$ 到 $v$ 的仿射奇异边。因为 $\partial[0,1]=[1]-[0]$，上述约定给出

$$
\mathrm{Sd}[0,1]=[b,1]-[b,0],\qquad
D[0,1]=[b,b,1]-[b,b,0]-[b,0,1].
$$

这里 $[b,b,1]$ 等是以给出的三点为顶点的仿射奇异三角形，允许重复顶点。将三个边界依次展开，

$$
\begin{aligned}
\partial D[0,1]
&=([b,1]-[b,1]+[b,b])
-([b,0]-[b,0]+[b,b])\\
&\quad-([0,1]-[b,1]+[b,0])\\
&=[b,1]-[b,0]-[0,1].
\end{aligned}
$$

这样一维细分的符号已直接进入链的等式，带重复顶点的项也在求边界时逐项抵消。

**命题 6.2（小链计算）**　包含 $C_*^{\mathcal U}(X)\hookrightarrow C_*(X)$ 诱导同调同构。对于子空间 $A$，取 $\mathcal U$ 在 $A$ 上的限制，则相对小链商复形到 $C_*(X,A)$ 也诱导同调同构。

**证明**　每条有限链都只涉及有限多个参数单纯形。在每张参数单纯形上用引理 2.4 作用于拉回的开覆盖，再用上面的直径估计，得对某个充分大的 $k$，$\mathrm{Sd}^{\,k}$ 后每一项都小。置 $D^{(k)}=\sum_{j=0}^{k-1}D\mathrm{Sd}^{\,j}$。逐项相加消去中间的 $\mathrm{Sd}^{\,j}$，给出

$$
\mathrm{Sd}^{\,k}z-z=\partial D^{(k)}z+D^{(k)}\partial z.
$$

相对闭链 $z$ 满足 $\partial z\in C_*(A)$。$D^{(k)}\partial z$ 仍在 $C_*(A)$，因为细分与锥同伦的项都落在原单纯形的像内。故在相对商中，左边是 $\partial D^{(k)}z$。同时 $\partial\mathrm{Sd}^{\,k}z=\mathrm{Sd}^{\,k}\partial z$ 在 $A$ 中且已是小链，因此细分代表来自相对小链。这给出满性。

若一条小的相对闭链 $z$ 在大复形中表示零，可写为 $z=\partial b+a$，其中 $a\in C_*(A)$。同时细分 $b,a$，直到两者都小，则

$$
\mathrm{Sd}^{\,k}z=\partial\mathrm{Sd}^{\,k}b+\mathrm{Sd}^{\,k}a
$$

已是在小复形中的相对边界。由于 $z$ 原来就小，所有 $D\mathrm{Sd}^{\,j}z$ 都落在 $z$ 中相应单纯形所在的覆盖成员内；对 $\partial z$ 的项同时还保留在 $A$ 中。因此上一等式 $\mathrm{Sd}^{\,k}z-z=\partial D^{(k)}z+D^{(k)}\partial z$ 在相对小链复形内同样给出同调，所以 $z$ 已经是相对小链的边界。取 $A=\varnothing$ 得普通版本。

## 6.3 切除与 Mayer–Vietoris

**定理 6.3（切除）**　设 $U\subseteq A\subseteq X$ 且 $\overline U\subseteq\operatorname{int}_X A$。包含

$$
(X\setminus U,A\setminus U)\hookrightarrow(X,A)
$$

诱导全部相对同调群的同构。

**证明**　令 $O=X\setminus\overline U$、$V=\operatorname{int}_X A$。由假设它们是 $X$ 的开覆盖。商掉在 $A$ 中的小链后，落在 $V$ 中的生成元全被消去，所以相对小链复形等于 $C_*(O)/C_*(O\cap A)$。对 $X\setminus U$，用同一开覆盖的限制，$O$ 不变，另一开集变为 $V\setminus U$，仍在 $A\setminus U$ 内。该空间对的相对小链复形也等于 $C_*(O)/C_*(O\cap A)$。这是逐项的比较：两个相对链群中保留的生成元都是像落在 $O$ 但并非全在 $O\cap A$ 的单纯形，微分都用同一取面公式，落在 $A$ 内的面取为零。故包含在相对小链上给出恒等。由命题 6.2 得所求。

**相对同调的商空间计算。** 设 $A$ 为非空闭子空间，且是某个开邻域 $N$ 的强变形收缩核。商映射 $q:(X,A)\to(X/A,*)$ 诱导 $H_n(X,A)\cong\widetilde H_n(X/A)$。首先，$N$ 中的收缩固定 $A$，故下降为 $q(N)$ 到压缩点的收缩；连续性用 $q|_N$ 的商性质及引理 1.3。$N$ 是饱和开集，故 $q(N)$ 开，压缩点又因 $A$ 闭而闭。空间对长正合列的比较，可把 $(X,A)$ 换成 $(X,N)$，把 $(X/A,*)$ 换成 $(X/A,q(N))$。分别切除 $A$ 和压缩点后，两空间对同胚，因为商映射在开补集上是双射的商映射。由切除，原比较也为同构。最后，非空带基点空间相对基点的同调就是约化同调。圆盘与它的边界适用此判据，邻域取外侧环带，收缩按半径径向推到边界。

若 $X=U\cup V$ 是两开集的并，可把小链拆成两块。具体地，有短正合列

$$
0\longrightarrow C_*(U\cap V)
\xrightarrow{c\mapsto(c,-c)}C_*(U)\oplus C_*(V)
\xrightarrow{(u,v)\mapsto u+v}C_*^{\{U,V\}}(X)
\longrightarrow 0.
$$

末箭头满，因为每条小单纯形来自其中一块。若 $u+v=0$，只有同时位于两块中的基单纯形才会抵消，所以中部核为首箭头的像。应用命题 6.1 与小链同构，得 **Mayer–Vietoris 长正合列**

$$
\cdots\to H_n(U\cap V)\to H_n(U)\oplus H_n(V)\to H_n(X)
\xrightarrow{\partial_*}H_{n-1}(U\cap V)\to\cdots.
$$

连接同态的代表可这样取：先把闭链换成小闭链 $u+v$，再取 $\partial u$，因为 $\partial u=-\partial v$ 确保它位于交叠中。若取增广复形，$-1$ 次仍由 $\mathbb Z\xrightarrow{(1,-1)}\mathbb Z^2\xrightarrow{+}\mathbb Z$ 正合，故约化同调也有对应版本。

对 $S^n$，$n\ge 1$，以去掉南极与去掉北极的两开集覆盖。两块各同胚于 $\mathbb R^n$，故约化同调为零。交叠中的点表示为 $(x,t)\in S^n$、$-1<t<1$，其中 $x\in\mathbb R^n$，于是

$$
(x,t)\longmapsto\left(x/\|x\|,t\right)
$$

给出交叠到 $S^{n-1}\times(-1,1)$ 的同胚，逆为 $(y,t)\mapsto(\sqrt{1-t^2}\,y,t)$。令 $t$ 线性变为零，得到交叠与赤道同伦等价。长正合列给出

$$
\widetilde H_k(S^n)\cong \widetilde H_{k-1}(S^{n-1}).
$$

由 $S^0$ 的两个点以及命题 5.2，归纳得 $\widetilde H_k(S^n)$ 在 $k=n$ 时为 $\mathbb Z$，在其余次数为零。这套计算把一个球面的同调逐级降到低一维的球面，随后可把同一办法用在逐个附着的胞腔上。

还可从这个算例读出 $\mathbb R^n$ 在原点的局部同调。设 $n\ge1$，在空间对 $(\mathbb R^n,\mathbb R^n\setminus\{0\})$ 中取 $U=\{x:\|x\|>1\}$，其闭包仍在 $\mathbb R^n\setminus\{0\}$ 内。切除后得到 $(D^n,D^n\setminus\{0\})$。圆盘可缩，去掉原点后可沿射线强变形收缩到 $S^{n-1}$。当 $k\ge1$，约化空间对长正合列中的两侧圆盘项都为零，因而连接同态给出

$$
H_k(\mathbb R^n,\mathbb R^n\setminus\{0\})
\cong \widetilde H_{k-1}(S^{n-1}).
$$

$k=0$ 时去掉原点后的空间仍非空，入映射在零次同调上满，因此相对群为零。唯一的非零局部群在次数 $n$ 上为 $\mathbb Z$。一个方向的选择，可以写成在连接同态下给出有向小球面生成元的那个局部类。

## 6.4 悬挂同构与映射的度数

取非空有限 CW 复形 $X$。把 $X\times[-1,1]$ 的两端分别压为顶点 $s_-,s_+$，得到非约化悬挂 $SX$。这是紧 Hausdorff 空间。原直积是紧 Hausdorff，两个被压缩的端面互不相交且闭，任两个等价类可取互不相交且饱和的开邻域。取 $U=SX\setminus\{s_-\}$、$V=SX\setminus\{s_+\}$。每块把高度线性推向留下的那个顶点，因而可缩。交叠是 $X\times(-1,1)$，沿高度方向收缩到赤道的 $X$。对有序覆盖 $(U,V)$ 取约化 Mayer–Vietoris 列，便有连接同构

$$
\partial_X:\widetilde H_{k+1}(SX;\mathbb Z)\xrightarrow{\ \cong\ }\widetilde H_k(X;\mathbb Z)\qquad(k\ge0).
$$

它与连续映射 $f:X\to Y$ 相容。$Sf$ 在悬挂坐标上按 $(x,t)\mapsto(f(x),t)$ 定义，逐块保持开覆盖，并在赤道上限制为 $f$。若 $u+v$ 是小闭链且两部分依次落在覆盖的两块里，连接态射由 $\partial u$ 给出。先作用 $Sf$ 得到的链满足 $\partial((Sf)_\#u)=(Sf)_\#(\partial u)$，这就是连接同构的自然性。

若给 $X$ 选定顶点 $x_0$，还可以把 $A=\{[x_0,t]:-1\le t\le1\}$ 在 $SX$ 中压为一点，得到约化悬挂 $\Sigma X$。在 $SX$ 的胞腔分解中，两个顶点为零胞腔，$X$ 的每个开胞腔乘 $(-1,1)$ 给出提高一维的开胞腔。特征圆盘为旧圆盘乘区间，侧壁粘到较低维胞腔，顶部与底部粘到顶点。有限个圆盘与柱体给出的商拓扑就是悬挂拓扑。因此 $A$ 是由一条边和它的两端组成的子复形。把 $A$ 沿自身收缩到一个顶点，由同伦延拓性质把该收缩从 $\operatorname{id}_{SX}$ 延拓到 $SX$。末态在 $A$ 上恒定，故下降为 $s:\Sigma X\to SX$。若 $q:SX\to\Sigma X$ 为商映射，这给出 $sq\simeq\operatorname{id}_{SX}$。再将整个同伦后复合 $q$，每个时刻都把 $A$ 送到一点，故沿 $q\times\operatorname{id}_I$ 下降，给出 $qs\simeq\operatorname{id}_{\Sigma X}$。

因此以 $\partial_X q_*^{-1}$ 也可把 $\widetilde H_{k+1}(\Sigma X)$ 识别为 $\widetilde H_k(X)$。商映射 $q$ 与保基点映射的悬挂交换，故这个识别仍然自然。对 $f:S^k\to S^k$，取 $k\ge1$，$f_*$ 在顶次同调上是乘 $\deg f$。自然性给出 $(\Sigma f)_*$ 乘同一个整数，于是悬挂保持度数。这一步将在第十一章中配合悬挂在同伦群上的稳定范围使用。

## 练习

<div data-mb-exercise="relative-interval-ends">

**练习 6.1**　取 $A=\{0,1\}\subset I$，用空间对长正合列计算 $H_n(I,A)$，并指出 $H_1(I,A)$ 的一个生成元。

</div>

<div data-mb-exercise="relative-circle-mv">

**练习 6.2**　将圆表示成两段可缩开弧的并，设交叠有两个道路连通分支。写出约化 Mayer–Vietoris 列中计算 $H_1(S^1)$ 的部分，并说明与两个交叠分支的系数差对应的环路怎样构造。

</div>

[查看第六章解答](SOLUTIONS.md#第六章)
