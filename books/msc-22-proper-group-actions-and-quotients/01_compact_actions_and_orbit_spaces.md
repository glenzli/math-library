# 第一章　从紧群的轨道得到 Hausdorff 商

在复平面中，把同一圆周上的点识别以后，留下的是一个半径参数。在别的空间中，轨道未必能由一条显式公式区分。要构造这样的商空间，可以先研究投影怎样搬运开集和闭集，再问不同轨道能否由不交的开邻域分开。对紧群作用，紧性正好把对单个群元素的局部分离变成对整个群同时有效的分离。

## 1.1　从一个点得到一条轨道

设 $G$ 是 Hausdorff 拓扑群，$X$ 是非空 Hausdorff 空间。一个**连续左作用**是连续映射 $G\times X\to X$，$(g,x)\mapsto gx$，满足 $ex=x$、$g(hx)=(gh)x$，其中 $e$ 为 $G$ 的单位元。固定 $g$ 时，$x\mapsto gx$ 是同胚，因为 $x\mapsto g^{-1}x$ 是其连续逆。

点 $x$ 的轨道为 $Gx=\{gx:g\in G\}$，稳定子为 $G_x=\{g:gx=x\}$。记由所有轨道组成的集合为 $G\backslash X$，并给它商拓扑。也就是子集 $V\subseteq G\backslash X$ 为开，恰当且仅当 $q^{-1}(V)$ 在 $X$ 中开，其中 $q(x)=Gx$。

对任意 $A\subseteq X$，有

$$
q^{-1}(q(A))=GA=\bigcup_{g\in G}gA.
$$

$GA$ 称为 $A$ 的轨道饱和集。这个等式说明，判断商中的集合是否开，可以在原空间中判断它的饱和集是否开。

**命题 1.1（投影是开映射）。** 对任意连续左作用，轨道投影 $q:X\to G\backslash X$ 都是开映射。令

$$
R=\{(y,x)\in X\times X:y\in Gx\}.
$$

则 $G\backslash X$ 为 Hausdorff 空间，当且仅当 $R$ 在 $X\times X$ 中闭。

**证明。** 若 $U\subseteq X$ 开，$GU$ 是各个开集 $gU$ 的并，故 $q(U)$ 开。若商空间 Hausdorff，$R$ 是商空间对角线在 $q\times q$ 下的原像，所以闭。

反过来，若 $R$ 闭，对于不同轨道的代表点 $x,y$，可取 $x,y$ 的开邻域 $U,V$，使 $U\times V$ 与 $R$ 不交。$q(U)$ 与 $q(V)$ 都开，且不能有公共轨道。否则可选 $u\in U,v\in V$ 同轨道，给出 $(u,v)\in R$。这便在商空间中分离了 $q(x),q(y)$。$\square$

## 1.2　对整个紧群同时控制

后面两次都要沿一个紧因子作投影。关键是把每个点各自得到的邻域变成一个共用的邻域。

**引理 1.2（沿紧空间投影）。** 设 $K$ 为紧空间、$Y$ 为任意拓扑空间。投影 $K\times Y\to Y$ 把闭集送到闭集。

**证明。** 设 $C\subseteq K\times Y$ 闭，$y$ 不在其投影中。对每个 $k\in K$，可取乘积开邻域 $U_k\times V_k$ 包含 $(k,y)$ 且与 $C$ 不交。选有限个 $U_k$ 覆盖 $K$，再把对应的 $V_k$ 相交为 $V$，就有 $K\times V$ 与 $C$ 不交。故 $V$ 与投影不交，投影的补集为开。$\square$

**定理 1.3（紧群作用的商）。** 若 $G$ 紧，则 $q:X\to G\backslash X$ 既开又闭，轨道关系 $R$ 闭，商空间 Hausdorff。每个轨道是紧集，而且商空间中任意紧集在 $q$ 下的逆像也是紧集。若 $X$ 局部紧，则 $G\backslash X$ 也局部紧。

**证明。** 对闭集 $F\subseteq X$，条件 $g^{-1}y\in F$ 给出 $G\times X$ 中的闭集，因为作用和求逆连续。沿 $G$ 投影得到 $GF$，它由引理 1.2 为闭集。$GF=q^{-1}(q(F))$，商拓扑因而给出 $q(F)$ 闭。$q$ 的开性由命题 1.1 得到。

在 $G\times X\times X$ 中，$\{(g,y,x):y=gx\}$ 是闭集。这是因为它是 $X$ 的对角线在连续映射 $(g,y,x)\mapsto(y,gx)$ 下的原像。沿紧因子 $G$ 投影就得到 $R$，所以 $R$ 闭。由命题 1.1，商空间 Hausdorff。轨道 $Gx$ 是紧群 $G$ 在连续映射 $g\mapsto gx$ 下的像，故紧。

设 $C\subseteq G\backslash X$ 紧。取 $q^{-1}(C)$ 的一个开覆盖，可把覆盖成员当作 $X$ 的开集在逆像上的限制。对每个 $b\in C$，有限个成员已覆盖紧纤维 $q^{-1}(\{b\})$，设相应的 $X$ 中开集之并为 $O_b$。由 $q$ 闭，$V_b=(G\backslash X)\setminus q(X\setminus O_b)$ 是 $b$ 的开邻域，且 $q^{-1}(V_b)\subseteq O_b$。有限个 $V_b$ 覆盖 $C$，对应有限个覆盖成员便覆盖 $q^{-1}(C)$，因此逆像紧。

若 $X$ 局部紧，任一点 $x$ 有紧邻域 $K$，即有开集 $U$ 满足 $x\in U\subseteq K$。$q(U)$ 是 $q(x)$ 的开邻域，包含在紧集 $q(K)$ 内。这正给出商空间每一点的紧邻域。$\square$

## 1.3　轨道自身是什么空间

$G_x$ 是子群，因为固定 $x$ 的两个元素的积及逆都固定 $x$。它也是闭的，因为 $\{x\}$ 在 Hausdorff 空间 $X$ 中闭，且 $G_x$ 是它在轨道映射 $g\mapsto gx$ 下的原像。对 $g\in G$，有 $G_{gx}=gG_xg^{-1}$。这一点由 $h(gx)=gx$ 等价于 $(g^{-1}hg)x=x$ 直接得到。

**定理 1.4（紧群轨道的齐性空间）。** 若 $G$ 紧，对每个 $x\in X$，有自然同胚

$$
G/G_x\longrightarrow Gx,\qquad gG_x\longmapsto gx.
$$

这里 $G/G_x$ 是左陪集空间，带 $G$ 到左陪集的商拓扑。轨道 $Gx$ 带从 $X$ 继承的子空间拓扑。

**证明。** $gx=hx$ 当且仅当 $h^{-1}g\in G_x$，也就是 $gG_x=hG_x$，所以映射良定义且双射。它与商投影的复合是连续的轨道映射，因此由商拓扑给定的连续性判据得到其连续性。$G/G_x$ 是紧空间 $G$ 的连续像，$Gx$ 作为 $X$ 的子空间为 Hausdorff。紧空间到 Hausdorff 空间的连续双射是同胚，因为闭子集的像紧且闭。$\square$

**例 1.5（复平面上的旋转）。** 令 $S^1=\{\lambda\in\mathbb C:|\lambda|=1\}$ 以 $\lambda z$ 作用在 $\mathbb C$ 上。非零 $z$ 的稳定子是 $\{1\}$，所以它的轨道同胚于 $S^1$。零点的整个稳定子是 $S^1$，轨道只有一个点。半径映射 $z\mapsto |z|$ 在轨道上恒定，下降为 $S^1\backslash\mathbb C\to[0,\infty)$ 的连续双射。其逆把 $r$ 送到非负实点 $r$ 的轨道，是连续映射 $[0,\infty)\to\mathbb C$ 与 $q$ 的复合。于是整个轨道空间是闭半直线。

紧群的每条轨道都紧。下一章允许群与轨道都非紧，转而问把一个紧集送去碰到另一个紧集的群元素能否统一留在某个紧集中。

## 习题

<div data-mb-exercise="action-01-quarter-turns">

**1.1　四次方给出的商。** 令四次单位根群 $C_4$ 通过复乘法作用在 $\mathbb C$ 上。求各点的稳定子，并证明 $z\mapsto z^4$ 给出 $C_4\backslash\mathbb C$ 到 $\mathbb C$ 的同胚。

</div>

<div data-mb-exercise="action-01-two-weights">

**1.2　两个转速的稳定子。** 令 $S^1$ 在 $\mathbb C^2$ 上按 $\lambda(z,w)=(\lambda z,\lambda^2w)$ 作用。分别求 $z\ne0$、$z=0,w\ne0$ 及 $(z,w)=(0,0)$ 时的稳定子，并用 $S^1/G_{(z,w)}$ 描述各类轨道的拓扑。

</div>

<div data-mb-exercise="action-01-coordinate-swap">

**1.3　把两个坐标排序。** 令二阶群交换 $\mathbb R^2$ 的两个坐标。证明其轨道空间同胚于闭半平面 $\{(a,b)\in\mathbb R^2:a\le b\}$，并求哪些轨道只有一个点。

</div>

<div data-mb-exercise="action-01-invariant-subspaces">

**1.4　先限制作用还是先取商。** 设 $G$ 紧，$Y\subseteq X$ 是 $G$ 不变的开子集或闭子集，带子空间拓扑。证明自然的 $G\backslash Y\to G\backslash X$ 是到 $q(Y)$ 的同胚，并说明其像相应为开集或闭集。

</div>

<div data-mb-exercise="action-01-diagonal-left-translation">

**1.5　两个点共同平移。** 令拓扑群 $G$ 左作用在 $G\times G$ 上，$k(a,b)=(ka,kb)$。证明此作用自由，且 $(a,b)\mapsto a^{-1}b$ 下降为轨道空间到 $G$ 的同胚。这个结论是否需要 $G$ 紧？

</div>
