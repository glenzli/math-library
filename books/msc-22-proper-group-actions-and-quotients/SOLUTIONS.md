# 习题解答

## 第一章

<div data-mb-solution="answer-action-01-quarter-turns" data-mb-for="action-01-quarter-turns">

**1.1。** 若 $z\ne0$，$\lambda z=z$ 蕴含 $\lambda=1$，故稳定子平凡。零点的稳定子是整个 $C_4$。映射 $p(z)=z^4$ 在轨道上恒定，且 $z^4=w^4$ 时，若 $w=0$ 则 $z=0$，若 $w\ne0$ 则 $z/w\in C_4$。每个复数都可取四次根，所以 $p$ 诱导轨道空间到 $\mathbb C$ 的连续双射。

为证明它是同胚，先证 $p$ 闭。设 $F\subseteq\mathbb C$ 闭，且 $z_j^4\in p(F)$ 收敛，其中 $z_j\in F$。由 $|z_j|^4=|z_j^4|$，原序列有界，可取收敛子序列，极限 $z$ 在 $F$ 中。由连续性，原来给定的极限就是 $z^4$。复平面中用序列可判别闭集，所以 $p(F)$ 闭。商空间中的闭集在 $q$ 下的逆像闭，而诱导双射把前者映到后者的 $p$ 像，因此诱导双射闭，故是同胚。

</div>

<div data-mb-solution="answer-action-01-two-weights" data-mb-for="action-01-two-weights">

**1.2。** 若 $z\ne0$，由 $\lambda z=z$ 得 $\lambda=1$。若 $z=0,w\ne0$，条件缩成 $\lambda^2=1$，稳定子是 $\{1,-1\}$。原点的稳定子是 $S^1$。由定理 1.4，第一类轨道同胚于 $S^1$。第二类轨道同胚于 $S^1/\{1,-1\}$，而平方映射 $\lambda\mapsto\lambda^2$ 诱导此商到 $S^1$ 的连续双射，因源紧、目标 Hausdorff 而为同胚。第三类轨道是单点。

</div>

<div data-mb-solution="answer-action-01-coordinate-swap" data-mb-for="action-01-coordinate-swap">

**1.3。** 令 $D=\{(a,b):a\le b\}$，映射

$$
(x,y)\longmapsto(\min(x,y),\max(x,y))
$$

连续，例如两个坐标可写成 $(x+y\mp |x-y|)/2$。它在每条轨道上恒定，且按顺序列出的两数恰好确定无序的两个坐标，因此下降为到 $D$ 的连续双射。其逆是包含映射 $D\hookrightarrow\mathbb R^2$ 后再取轨道，因而连续。轨道为单点恰当且仅当 $x=y$，对应于 $D$ 的边界直线。

</div>

<div data-mb-solution="answer-action-01-invariant-subspaces" data-mb-for="action-01-invariant-subspaces">

**1.4。** 因 $Y$ 不变，$Y$ 中各轨道就是 $X$ 中包含在 $Y$ 内的轨道，包含映射诱导连续双射 $\rho:G\backslash Y\to q(Y)$。连续性来自复合 $Y\hookrightarrow X\xrightarrow{q}G\backslash X$ 及商拓扑。

若 $Y$ 开，$G\backslash Y$ 中任意开集的原像开于 $Y$，也开于 $X$，其 $q$ 像开，从而 $\rho$ 是开映射。若 $Y$ 闭，$G\backslash Y$ 中任意闭集的原像闭于 $Y$，也闭于 $X$，其 $q$ 像由定理 1.3 为闭，从而 $\rho$ 是闭映射。两种情形都得到同胚。$q(Y)$ 相应开或闭，也由 $q$ 的开性或闭性直接得到。

</div>

<div data-mb-solution="answer-action-01-diagonal-left-translation" data-mb-for="action-01-diagonal-left-translation">

**1.5。** 若 $k(a,b)=(a,b)$，仅从 $ka=a$ 就得 $k=e$，故作用自由。$(ka)^{-1}(kb)=a^{-1}b$，所以连续映射 $(a,b)\mapsto a^{-1}b$ 下降到轨道空间。若 $a^{-1}b=c^{-1}d=t$，则 $(a,b)=(a,at)$、$(c,d)=(c,ct)$，后者由前者左乘 $ca^{-1}$ 得到。因此下降映射单射，并且每个 $t\in G$ 由轨道 $q(e,t)$ 给出，故满。逆映射 $t\mapsto q(e,t)$ 连续，给出同胚。证明只用了群运算与商拓扑的连续性，对非紧 $G$ 同样成立。

</div>

## 第二章

<div data-mb-solution="answer-action-02-lattice-covering" data-mb-for="action-02-lattice-covering">

**2.1。** 若 $m+x=x$，则 $m=0$，故作用自由。对任意紧集 $K,L\subseteq\mathbb R^2$，$T(K,L)=(L-K)\cap\mathbb Z^2$。$L-K$ 是紧集 $L\times K$ 的差映射的像，故有界，只含有限个格点，所以作用真。定理 2.4 给出覆盖。

映射 $(x_1,x_2)\mapsto(e^{2\pi i x_1},e^{2\pi i x_2})$ 连续且满，两个输入同像恰当且仅当差向量属于 $\mathbb Z^2$，所以诱导轨道空间到 $S^1\times S^1$ 的连续双射。每个轨道都在紧方形 $[0,1]^2$ 内有代表，故轨道空间紧。目标 Hausdorff，因而这是同胚。

</div>

<div data-mb-solution="answer-action-02-projection-not-closed" data-mb-for="action-02-projection-not-closed">

**2.2。** 记 $\operatorname{pr}_1$ 为第一坐标投影。对两个紧集 $K,L\subseteq\mathbb R^2$，若 $t\in T(K,L)$，则 $t$ 属于紧集 $\operatorname{pr}_1(L)-\operatorname{pr}_1(K)$。$T(K,L)$ 又是闭集，故紧，由定理 2.1 得作用真。

每条轨道是一条水平直线，第二坐标投影因而诱导轨道空间到 $\mathbb R$ 的连续双射。其逆为 $y\mapsto q(0,y)$，连续。闭集 $F=\{(x,y):xy=1\}$ 投影到 $\mathbb R\setminus\{0\}$，这不是闭集。该投影不是覆盖，因为没有一点的任一开邻域能使投影单射。实际上，任何包含 $(x,y)$ 的开集都含有另一个第二坐标相同的点。

</div>

<div data-mb-solution="answer-action-02-trivial-noncompact-group" data-mb-for="action-02-trivial-noncompact-group">

**2.3。** 每条轨道是单点，轨道投影 $q:X\to G\backslash X$ 是同胚，所以是真映射，商空间也是 Hausdorff。此时 $\Phi(g,x)=(x,x)$。固定 $x$，紧集 $\{(x,x)\}$ 的逆像是 $G\times\{x\}$，它同胚于非紧的 $G$，因此 $\Phi$ 不真。

</div>

<div data-mb-solution="answer-action-02-closed-subgroup" data-mb-for="action-02-closed-subgroup">

**2.4。** 若 $H$ 是 $G$ 的闭子群，则对任意 $C\subseteq X\times X$ 紧，有

$$
\Phi_H^{-1}(C)=(H\times X)\cap\Phi_G^{-1}(C).
$$

右边是紧空间 $\Phi_G^{-1}(C)$ 的闭子集，故紧。这便在子空间拓扑下证出 $H$ 的作用真。

$\mathbb R$ 对自身的平移作用真，因为 $\Phi(g,x)=(g+x,x)$ 是 $\mathbb R^2$ 的同胚，逆为 $(y,x)\mapsto(y-x,x)$。对离散拓扑的 $\mathbb Q$，输运子变成 $\mathbb Q\cap[-1,1]$，因为 $[0,1]-[0,1]=[-1,1]$。此集合是无限离散空间，所以不紧，限制所得的作用不真。这里 $\mathbb Q$ 的像在 $\mathbb R$ 中不是闭子群，而且采用的是离散拓扑。

</div>

<div data-mb-solution="answer-action-02-multiplicative-cover" data-mb-for="action-02-multiplicative-cover">

**2.5。** 同胚 $x\mapsto\log_2 x$ 把放缩作用送到 $\mathbb R$ 上的整数平移，因为 $\log_2(2^n x)=n+\log_2 x$。这直接给出自由性。两个紧集的像仍紧，输运子等于两像在平移作用中的输运子，由例 2.5 得有限，所以作用真。覆到圆周的映射为

$$
x\longmapsto e^{2\pi i\log_2 x}.
$$

它是例 2.5 的覆盖与该同胚的复合，所以为覆盖。若圆周上的点记为 $e^{2\pi i\theta}$，则其纤维为 $\{2^{\theta+n}:n\in\mathbb Z\}$，因为指数相等恰等价于 $\log_2 x-\theta$ 是整数。

</div>
