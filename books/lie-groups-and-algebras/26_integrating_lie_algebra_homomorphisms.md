# 第二十六章　李代数同态怎样积分为李群同态

三维旋转的双覆盖在单位元有可逆的微分。于是可以把三维旋转的一小步换算为单位四元数的一小步。如果这些小步真能组合成从旋转群回到单位四元数群的同态，整圈旋转的两端就应当仍有同一个像。然而，这一圈从单位四元数 $1$ 出发，最后到的是 $-1$。现在要弄清怎样把微分给出的小步拼成群同态，以及回路会在哪一步妨碍拼接。[第七章的旋转回路](07_su2_so3_and_the_double_cover.md#74-一条旋转回路能否缩掉)

## 26.1 把微分的图变成一个子群

设 $G,H$ 为有限维实李群，流形取无边界、Hausdorff、第二可数的约定。单位元分别记为 $e_G,e_H$，李代数 $\mathfrak g=T_{e_G}G$、$\mathfrak h=T_{e_H}H$ 的括号由左不变向量场给出。对李群同态 $F:G\to H$ 写 $DF=(dF)_{e_G}$。由 $F\circ L_g=L_{F(g)}\circ F$ 可知，$F$ 将对应的左不变场联系起来。对目标函数作两次拉回求导再相减，可用第六章的链式法则论证得到 $DF$ 保持括号。[第六章的商李代数](06_lie_group_homomorphisms_and_kernels.md#67-何时可以相乘两个陪集)

给定实李代数同态 $\ell:\mathfrak g\to\mathfrak h$，考察其图
$$
\Gamma_\ell=\{(X,\ell(X)):X\in\mathfrak g\}\subseteq\mathfrak g\oplus\mathfrak h.
$$
直积李群的左平移逐分量进行，直积中的左不变场由两个各自只依赖本分量的场组成。对两个分量分别求导，括号也逐分量计算。因此
$$
[(X,\ell(X)),(Y,\ell(Y))]=([X,Y],\ell([X,Y])),
$$
所以 $\Gamma_\ell$ 是 $G\times H$ 的李代数的一个子代数。若所求同态存在，$g\mapsto(g,F(g))$ 的微分正好给出这个子代数。接下来先把 $\Gamma_\ell$ 本身积分为某个连通群。

**外部输入定理（李子代数的连通积分子群）。** 设 $P$ 是有限维实李群，$\mathfrak s\subseteq T_eP$ 是李子代数。则有唯一的连通浸入李子群 $S$，其内在李群结构使包含 $i:S\to P$ 是单射光滑浸入同态，且 $Di(T_eS)=\mathfrak s$。这里的浸入指微分处处单射。$S$ 自身的流形拓扑可以比从 $P$ 继承的相对拓扑更细。本章调用这个定理来构造图子代数的积分子群。出处用左不变的对合分布和通过单位元的叶，证明存在性与唯一性。[Lee《Introduction to Smooth Manifolds》第 2 版，定理 19.26，第 506–507 页](https://doi.org/10.1007/978-1-4419-9982-5_19)

当第一投影 $S\to G$ 的微分是同构时，它会在单位元附近给出一个局部反函数。它在全群上取得哪些点、一个点可能有几个原像，须用群平移追踪。

**引理 26.1（单位元处可逆的微分给出覆盖）。** 设 $q:L\to G$ 是有限维实李群之间的光滑同态，$G$ 连通，且 $Dq$ 是线性同构。则 $q$ 是满射覆盖，在每张覆盖片上都是微分同胚。若 $L$ 连通且 $G$ 单连通，则 $q$ 是李群同构。

**证明。** 逆函数定理给出单位元开邻域 $U\subseteq L$、$V\subseteq G$，使 $q|_U:U\to V$ 为微分同胚。$q(L)$ 是含 $V$ 的子群，因而开；它的其他陪集也开，故 $q(L)$ 同时闭。连通性给出 $q(L)=G$。令 $K=\ker q$。任一 $x\in q^{-1}(V)$ 都有唯一的 $u\in U$ 满足 $q(u)=q(x)$，所以 $x u^{-1}\in K$。于是 $q^{-1}(V)=\bigcup_{k\in K} kU$。若 $ku=k'u'$，先用 $q$ 得 $u=u'$，再得 $k=k'$。每张片 $kU$ 通过左平移识别为 $U$，而对任意 $g\in G$，选 $q(l)=g$ 后可用 $l$ 左平移这些片，为 $gV$ 得到同样分解。这是第六章定理 6.8 的覆盖构造，此处只用了李群的光滑平移。

若 $L$ 连通，它作为局部道路连通的流形也道路连通。从一个纤维点到同纤维另一点取路径。投影为一条回路，在单连通的 $G$ 中可以保端点缩成常值。由引理 7.5，原路径与从同一点出发的常值提升有相同终点。因此每个纤维只有一点。双射的局部微分同胚具有光滑的全局逆，该逆也保持乘法。

**定理 26.2（同态积分，李第二定理）。** 若 $G$ 连通且单连通，对任意实李代数同态 $\ell:\mathfrak g\to\mathfrak h$，存在唯一李群同态 $F:G\to H$，使 $DF=\ell$。

**证明。** 用连通积分子群定理取对应于 $\Gamma_\ell$ 的 $S$，令 $p_1=\operatorname{pr}_G\circ i:S\to G$、$p_2=\operatorname{pr}_H\circ i:S\to H$。在单位元处，$Dp_1$ 是 $Di:T_eS\to\Gamma_\ell$ 与 $(X,\ell(X))\mapsto X$ 的复合，故为线性同构。引理 26.1 说明 $p_1$ 是李群同构。于是取 $F=p_2\circ p_1^{-1}$。它光滑且保持乘法，微分是 $X\mapsto(X,\ell(X))\mapsto\ell(X)$。

若 $F'$ 是另一解，其图 $\{(g,F'(g)):g\in G\}$ 是连通嵌入李子群。事实上，$(g,h)\mapsto(g,F'(g)^{-1}h)$ 是微分同胚，把图送到 $G\times\{e_H\}$；图的群运算通过第一投影与 $G$ 一致。图的单位元微分像为 $\Gamma_\ell$。连通积分子群的唯一性给出两幅图是同一个集合，故 $F'=F$。

**推论 26.3（一般李群的指数）。** 对 $X\in\mathfrak g$，存在唯一的光滑同态 $\gamma_X:(\mathbb R,+)\to G$ 满足 $\gamma_X'(0)=X$。令 $\exp_G(X)=\gamma_X(1)$，则 $\exp_G:\mathfrak g\to G$ 光滑，$(d\exp_G)_0=\operatorname{id}_{\mathfrak g}$，且 $\gamma_X(t)=\exp_G(tX)$ 对所有 $t\in\mathbb R$ 成立。对李群同态 $F:G\to H$，有 $F(\exp_G X)=\exp_H(DF(X))$。

**证明。** 加法群 $\mathbb R$ 连通且单连通，线性映射 $a\mapsto aX$ 保持括号，因为 $[X,X]=0$。定理 26.2 给出 $\gamma_X$。对固定的 $t$，两条关于 $s$ 的同态 $\gamma_X(ts)$ 和 $\gamma_{tX}(s)$ 有相同的初速度 $tX$，故相同。令 $s=1$ 得指数公式；它在 $t=0$ 的导数给出 $(d\exp_G)_0X=X$，其中光滑性如下说明。

在 $\mathfrak g\times G$ 上考虑光滑向量场 $(X,g)\mapsto (0,(dL_g)_{e_G}X)$。群乘法的微分随 $g$ 光滑，所以这确是光滑场。从 $(X,g)$ 出发的积分曲线是 $t\mapsto(X,g\gamma_X(t))$，由同态关系在任意时刻求导可核对速度方程。它对所有实 $t$ 有定义。光滑向量场的唯一最大流随初值及时间光滑，因此取初值 $(X,e_G)$、时间 $1$、再投影到 $G$，得到光滑的 $\exp_G$。最后，$F\circ\gamma_X$ 是初速度为 $DF(X)$ 的单参数子群，故等于 $\gamma_{DF(X)}$，令时间为 $1$ 即得相容式。[Lee《Introduction to Smooth Manifolds》第 2 版，定理 9.12](https://doi.org/10.1007/978-1-4419-9982-5_9)

## 26.2 给普遍覆盖加上群乘法

在连通但非单连通的 $G$ 上，路径在端点固定的同伦下仍可能有许多种走法。先用普遍覆盖区分这些走法。按《代数拓扑》第三章定理 3.4，对道路连通、局部道路连通、半局部单连通的空间，平凡基本群子群对应一张道路连通且单连通的覆盖。取有指定基点的单连通、局部道路连通空间作为源时，到被覆盖空间的保基点连续映射有唯一的保基点提升。这是该章 §3.1 的映射提升判据。连通李群满足这些局部条件，因为每点有坐标球邻域。

**定理 26.4（连通李群的普遍覆盖李群）。** 设 $G$ 连通。给定拓扑普遍覆盖 $\pi:\widetilde G\to G$ 和一个位于 $e_G$ 上方的点 $\tilde e$，$\widetilde G$ 有唯一的李群结构使 $\tilde e$ 为单位元、$\pi$ 是局部微分同胚同态。$\ker\pi$ 闭、离散且在中心。

**证明。** 先在每张覆盖片上用 $\pi$ 拉回 $G$ 的坐标。两张坐标在重叠上的变换是底空间的坐标变换，所以光滑。这给出无边界的局部欧氏结构。不同投影的点能用底空间的开邻域分离；同一投影的不同点能用不交覆盖片分离，故 $\widetilde G$ Hausdorff。

为了检查第二可数性，取 $G$ 的一组可数均匀覆盖开集，覆盖整个 $G$；这样的子覆盖由第二可数性取得。把这组开集在 $\widetilde G$ 中的每张片看成一个顶点，交非空的两片相邻。任一片本身第二可数，在任一种底开集上方，与这片相交的诸片给出两两不交的非空相对开集，所以只有可数多张。底开集共有可数多种，故任一片只有可数多个相邻片。从一张固定片出发，经过有限次相交可到达的片仍可数。它们的并是开集，其他片的并也是开集且与它不交。$\widetilde G$ 连通，故每张片都可到达。将这些片的可数基合并，便得到 $\widetilde G$ 的可数基。

令 $m$ 和 $\iota$ 分别为 $G$ 的乘法与求逆。有限个 $\widetilde G$ 的直积仍单连通，因为每个环路可以逐分量收缩，并可把各分量的收缩取直积。因而 $m\circ(\pi\times\pi)$ 有唯一连续提升 $\widetilde m:\widetilde G\times\widetilde G\to\widetilde G$，在 $(\tilde e,\tilde e)$ 取值 $\tilde e$。同理，$\iota\circ\pi$ 有唯一提升 $\widetilde\iota$，在 $\tilde e$ 取值 $\tilde e$。二者都光滑，因为在任意输出点附近，可以把提升写成 $\pi$ 的一张光滑局部逆与光滑底映射的复合。对结合律，两种复合都是同一底映射 $(x,y,z)\mapsto\pi(x)\pi(y)\pi(z)$ 的提升，并在 $(\tilde e,\tilde e,\tilde e)$ 相同，从而处处相同。对左右单位律，两种复合与恒等映射都是 $\pi$ 的同基点提升。对左右逆元律，比较的则是常值映射的提升。这样得到李群结构，且 $\pi$ 保持乘法。

任何满足要求的流形结构都需由 $\pi$ 的局部逆给出同样的坐标，而乘法与求逆已由指定单位元处的提升唯一性确定。核 $\pi^{-1}(\{e_G\})$ 闭且离散。对 $k\in\ker\pi$，连续映射 $x\mapsto xkx^{-1}$ 取值于离散的核。由于 $\widetilde G$ 连通，它的值恒为在 $\tilde e$ 处的值 $k$，故核在中心。

## 26.3 回路上的下降条件

在普遍覆盖上，李代数同态已经可以积分。要在原群上使用这个积分，同一原像纤维中的不同点必须有相同的像。

**定理 26.5（对覆盖核的下降判据）。** 设 $G$ 连通，$\pi:\widetilde G\to G$ 为定理 26.4 的覆盖同态，$K=\ker\pi$。给定实李代数同态 $\ell:\mathfrak g\to\mathfrak h$，令 $\widetilde F:\widetilde G\to H$ 是积分 $\ell\circ D\pi$ 所得的唯一同态。存在同态 $F:G\to H$ 使 $DF=\ell$，当且仅当
$$
\widetilde F(k)=e_H \qquad \text{对任意 } k\in K.
$$
若存在，$F$ 唯一。等价地，沿每条以 $e_G$ 为起点和终点的回路，从 $\tilde e$ 起升后得到的终点必须被 $\widetilde F$ 送到 $e_H$。

**证明。** 若 $DF=\ell$，则 $F\circ\pi$ 的单位元微分为 $\ell\circ D\pi$，所以由定理 26.2 有 $F\circ\pi=\widetilde F$，从而 $\widetilde F$ 消去 $K$。反过来，若 $\widetilde F$ 消去 $K$，按定理 6.12，它唯一分解为 $\widetilde G\to\widetilde G/K$ 再到 $H$。同一定理把 $\widetilde G/K$ 经 $\pi$ 识别为 $G$，故得到光滑同态 $F$。因为 $DF\circ D\pi=\ell\circ D\pi$ 且 $D\pi$ 可逆，有 $DF=\ell$。两个候选同态若有相同微分，它们与 $\pi$ 的复合相同，而 $\pi$ 满射，故二者相同。

以 $e_G$ 为起终点的回路的提升终点必在 $\pi^{-1}(e_G)=K$。反过来，$\widetilde G$ 道路连通，从 $\tilde e$ 到任给 $k\in K$ 的路径投影恰是一条这样的回路，路径提升的唯一性保证它从 $\tilde e$ 起升后到达 $k$。因此回路表述与核条件等价。

## 26.4 两种回路留下的终点

**例题 26.6（圆周上的整数条件）。** 用 $\mathbb R\ni t\mapsto e^{\mathrm i t}\in S^1$ 的参数，识别 $T_1S^1=\mathrm i\mathbb R$。设 $\ell(\mathrm i u)=\mathrm i a u$，其中 $a\in\mathbb R$。何时存在微分为 $\ell$ 的圆到圆的李群同态？

**解。** $\pi(t)=e^{\mathrm i t}$ 是普遍覆盖，$K=2\pi\mathbb Z$，而 $\ell\circ D\pi$ 把 $u$ 送到 $\mathrm i a u$。显式同态 $\widetilde F(t)=e^{\mathrm i a t}$ 具有这个微分，故是唯一积分。它消去 $K$ 当且仅当 $e^{2\pi\mathrm i a}=1$，也就是 $a\in\mathbb Z$。此时 $F(z)=z^a$。若 $a$ 无理，曲线 $t\mapsto(e^{\mathrm i t},e^{\mathrm i a t})$ 是单射浸入同态，单位元微分的像恰是 $\Gamma_\ell$。给它的像赋予从 $\mathbb R$ 搬来的李群结构，由积分子群定理的唯一性知这正是 $\Gamma_\ell$ 的连通积分子群。第六章反例 6.6 说明它在环面中稠密且为真子群，故相对拓扑下不可能是嵌入李子群。它以自身拓扑向第一分量投影，得到的正是普遍覆盖 $\pi$。

**例题 26.7（从三维旋转回到四元数）。** 记 $\rho:\mathrm{SU}(2)\to\mathrm{SO}(3)$ 为第七章的双覆盖。判断 $(D\rho)^{-1}:\mathfrak{so}(3)\to\mathfrak{su}(2)$ 能否成为李群同态的微分。

**解。** $\mathrm{SU}(2)\simeq S^3$ 单连通，故 $\rho$ 是 $\mathrm{SO}(3)$ 的普遍覆盖同态，核为 $\{1,-1\}$。在覆盖上需积分 $(D\rho)^{-1}\circ D\rho=\operatorname{id}_{\mathfrak{su}(2)}$。由定理 26.2，所得同态是 $\mathrm{SU}(2)$ 的恒等映射。它把 $-1$ 仍送到 $-1$，所以无法下降。绕固定轴一圈的回路从 $1$ 起升时，终点正是这个妨碍下降的 $-1$。

## 26.5 一个李代数有哪些连通实现

前面的积分从两个已有的李群出发。若只给定一个抽象李代数，存在性的第一步是把它放进一个能够取切空间的群里。对某个矩阵群做到这一步以后，换成单连通覆盖，便可用定理 26.2 比较各种实现。

**外部输入定理（Ado 定理的实域情形）。** 设 $\mathfrak a$ 是有限维实李代数。存在有限维实向量空间 $V$ 和单射李代数同态 $r:\mathfrak a\to\mathfrak{gl}(V)$，其中 $\mathfrak{gl}(V)=\operatorname{End}_{\mathbb R}(V)$ 取交换子括号。这里的忠实性是 $r$ 的单射性，用来把 $\mathfrak a$ 识别为一个矩阵李子代数。调用的是特征零版本在实数域上的结论。[Milne《Lie Algebras, Algebraic Groups, and Lie Groups》v2.00，定理 6.27](https://jmilne.org/math/CourseNotes/LAG.pdf#page=64)

**定理 26.8（李第三定理）。** 对任意有限维实李代数 $\mathfrak a$，存在单连通李群 $G_{\mathrm{sc}}$ 和李代数同构 $j:\mathfrak a\to\operatorname{Lie}(G_{\mathrm{sc}})$。若 $(G'_{\mathrm{sc}},j')$ 是另一个这样的实现，则存在唯一李群同构 $F:G_{\mathrm{sc}}\to G'_{\mathrm{sc}}$ 满足 $DF\circ j=j'$。

**证明。** 取 Ado 定理给出的 $r$。必要时给表示空间直加一个一维平凡表示，使 $\dim V\ge1$。$\mathrm{GL}(V)$ 的单位元切空间是 $\mathfrak{gl}(V)$，括号是矩阵交换子。按 §26.1 的连通积分子群定理，存在连通浸入李子群 $L$，其包含 $i:L\to\mathrm{GL}(V)$ 的微分把 $\operatorname{Lie}(L)$ 同构到 $r(\mathfrak a)$。关键是以 $L$ 的内在流形结构取覆盖。定理 26.4 给出它的单连通覆盖李群 $\pi:G_{\mathrm{sc}}\to L$，$D\pi$ 是李代数同构，所以
$$
j=(D\pi)^{-1}\circ (Di)^{-1}\circ r
$$
是所需识别，其中 $(Di)^{-1}$ 定义在 $r(\mathfrak a)$ 上。

若还有 $(G'_{\mathrm{sc}},j')$，则 $j'\circ j^{-1}$ 和 $j\circ(j')^{-1}$ 可按定理 26.2 分别积分为 $F:G_{\mathrm{sc}}\to G'_{\mathrm{sc}}$ 和 $E:G'_{\mathrm{sc}}\to G_{\mathrm{sc}}$。两个方向的复合均有恒等微分，由该定理的唯一性，它们都是相应群的恒等映射。于是 $F$ 是所需的同构，唯一性也来自同一定理。

**定理 26.9（连通实现由离散中心商给出）。** 固定定理 26.8 中的 $(G_{\mathrm{sc}},j)$。对任意连通李群 $G$ 和指定的同构 $\iota:\mathfrak a\to\operatorname{Lie}(G)$，存在唯一覆盖同态 $p:G_{\mathrm{sc}}\to G$ 使 $Dp\circ j=\iota$。它的核 $\Gamma$ 是闭离散中心子群，且 $p$ 给出 $G_{\mathrm{sc}}/\Gamma\simeq G$。反过来，每个在相对拓扑下离散的中心子群 $\Gamma\subseteq Z(G_{\mathrm{sc}})$ 都给出一个这样的连通实现。

对两个离散中心子群 $\Gamma_1,\Gamma_2$，记 $q_i$ 为相应商投影，用 $Dq_i\circ j$ 识别商群李代数。若要求商群同构与这两个识别相容，则同构存在当且仅当 $\Gamma_1=\Gamma_2$。若只比较李群本身，则同构存在当且仅当 $G_{\mathrm{sc}}$ 的某个李群自同构将 $\Gamma_1$ 送到 $\Gamma_2$。

**证明。** 由定理 26.2 将 $\iota\circ j^{-1}$ 积分为 $p$。其微分可逆，引理 26.1 保证它满射且为覆盖。核因 $G$ 的单位元闭而闭，因覆盖的局部微分同胚而离散。对 $k\in\Gamma$，共轭映射 $x\mapsto xkx^{-1}$ 从连通的 $G_{\mathrm{sc}}$ 取值于离散的 $\Gamma$，故恒为它在单位元的值 $k$。因此 $\Gamma$ 在中心，定理 6.12 将 $G_{\mathrm{sc}}/\Gamma$ 识别为 $G$。

反过来，离散子群 $\Gamma$ 的单位元有环境开邻域 $U$，使 $U\cap\Gamma=\{e\}$。闭包 $\overline\Gamma$ 是子群，且 $U\cap\overline\Gamma=\{e\}$，因为 $U$ 开而 $\{e\}$ 在 $U$ 中闭。对任意 $x\in\overline\Gamma$，开邻域 $xU$ 含某个 $\gamma\in\Gamma$，于是 $x^{-1}\gamma\in U\cap\overline\Gamma$，故 $x=\gamma$。这证明 $\Gamma$ 闭。若它在中心，就同时正规，故定理 6.12 构造商李群。它连通，而商投影 $q_\Gamma$ 的单位元微分核是 $T_e\Gamma=\{0\}$，微分也满射，所以 $Dq_\Gamma\circ j$ 给出所需识别。

若一个同构 $F:G_{\mathrm{sc}}/\Gamma_1\to G_{\mathrm{sc}}/\Gamma_2$ 相容于指定的李代数识别，则 $Fq_1$ 和 $q_2$ 有相同的微分。由定理 26.2，$Fq_1=q_2$，比较核得 $\Gamma_1=\Gamma_2$。反之，两个子群相等时可取恒等同构。

对任意李群同构 $F$，将李代数自同构 $(Dq_2)^{-1} DF\,Dq_1$ 积分为 $A:G_{\mathrm{sc}}\to G_{\mathrm{sc}}$。由定理 26.8 的唯一性论证，$A$ 是李群自同构。$q_2 A$ 和 $F q_1$ 有相同微分，所以二者相同，比较核得 $A^{-1}(\Gamma_2)=\Gamma_1$。反之，若 $A(\Gamma_1)=\Gamma_2$，则 $q_2 A$ 消去 $\Gamma_1$，按商同态的分解性给出两商之间的同态。用 $A^{-1}$ 同样构造反向同态，由 $q_1,q_2$ 的满射性，两者互为逆。

**例题 26.10（三维旋转李代数的两种实现）。** 分类李代数同构于 $\mathfrak{so}(3)$ 的连通实李群。

**解。** 由第七章，$\mathrm{SU}(2)$ 单连通，且 $D\rho$ 将它的李代数同构到 $\mathfrak{so}(3)$。在单位四元数模型中，若 $q$ 是 $\mathrm{SU}(2)$ 的中心元，它与纯虚的三个单位四元数 $\mathbf i,\mathbf j,\mathbf k$ 都交换，所以其共轭作用在纯虚空间上恒等。由第七章定理 7.4，$q\in\ker\rho=\{1,-1\}$。反过来，$1,-1$ 都是中心元。因此中心恰有两个元素，离散中心子群只有平凡子群和整个中心。相应的连通群是 $\mathrm{SU}(2)$ 与 $\mathrm{SO}(3)$。前者单连通而后者有二阶基本群，因而两者互不同构。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1（环面上的整矩阵）。** 用 $\mathbb R^2\to S^1\times S^1$、$(x,y)\mapsto(e^{\mathrm i x},e^{\mathrm i y})$ 将单位元切空间识别为 $\mathbb R^2$。给定实二阶矩阵 $A$，何时它是环面自同态的微分？写出 $A=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$ 对应的同态，求其核。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2（矩阵指数的整圈条件）。** 给定 $C\in M_2(\mathbb R)$，用 $t\mapsto e^{\mathrm i t}$ 的初速度确定从 $T_1 S^1$ 到 $T_I\mathrm{GL}_2(\mathbb R)$ 的线性映射 $\mathrm i u\mapsto uC$。证明它能积分为圆到可逆矩阵群的同态当且仅当 $e^{2\pi C}=I_2$。分别检验
$$
C=\begin{pmatrix}0&-4\\1&0\end{pmatrix}
\qquad\text{和}\qquad
C=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3（哪些对称幂能下降）。** 对整数 $n\ge0$，令 $\rho_n:\mathrm{SU}(2)\to\mathrm{GL}(\mathrm{Sym}^n\mathbb C^2)$ 是第十一章的对称幂表示。证明 $D\rho_n\circ(D\rho)^{-1}$ 能积分为 $\mathrm{SO}(3)$ 上的表示当且仅当 $n$ 为偶数，其中 $\rho$ 是第七章的双覆盖。说明此结论怎样包含 $n=0$ 和 $n=1$。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4（把同态移到两个普遍覆盖上）。** 设 $f:G\to H$ 是连通李群之间的光滑同态，$\pi_G:\widetilde G\to G$ 与 $\pi_H:\widetilde H\to H$ 为普遍覆盖同态。证明有唯一的光滑同态 $\tilde f:\widetilde G\to\widetilde H$ 满足 $\pi_H\tilde f=f\pi_G$，并写出它在单位元的微分。对 $G=H=S^1$、$f(z)=z^m$、$m\in\mathbb Z$，用角度覆盖求出 $\tilde f$ 及其在覆盖核上的限制。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5（微分同构何时来自群同构）。** 设 $G,H$ 连通，$\ell:\mathfrak g\to\mathfrak h$ 是李代数同构。用 $D\pi_G,D\pi_H$ 把 $\ell$ 搬到普遍覆盖李代数之间。证明所得积分 $\widetilde F:\widetilde G\to\widetilde H$ 是李群同构，且恰在 $\widetilde F(\ker\pi_G)=\ker\pi_H$ 时，$\ell$ 是某个 $G\to H$ 的李群同构的微分。

</div>

<div data-mb-exercise="ch26-ex06">

**练习 26.6（二维交换李代数的全局形式）。** 设 $G$ 连通，$\operatorname{Lie}(G)$ 是二维交换实李代数。利用定理 26.9，证明 $G$ 同构于 $\mathbb R^2$、$\mathbb R\times S^1$、$S^1\times S^1$ 之一，并说明三者为何互不同构。提示可按离散子群张成的实线性空间的维数分类。

</div>

<div data-mb-exercise="ch26-ex07">

**练习 26.7（Heisenberg 群的中心方向取商）。** 令 $P(x,y,z)=\left(\begin{smallmatrix}1&x&z\\0&1&y\\0&0&1\end{smallmatrix}\right)$，$x,y,z\in\mathbb R$，记这些矩阵组成的群为 $N$。求其中心，并分类李代数同构于 $\operatorname{Lie}(N)$ 的连通李群。说明不同正数 $a$ 所给的中心格点子群 $\{P(0,0,ma):m\in\mathbb Z\}$ 为什么给出互相同构的商。

</div>

<div data-mb-exercise="ch26-ex08">

**练习 26.8（固定识别后的圆）。** 对 $a>0$，写 $G_a=\mathbb R/a\mathbb Z$、$q_a:\mathbb R\to G_a$。用 $Dq_a$ 将 $\mathbb R$ 识别为 $\operatorname{Lie}(G_a)$。给定 $a,b>0$，求 $G_a\to G_b$ 的任意同构在这些识别下可能的微分，并判断在何时存在微分为 $1$ 的同构。

</div>
