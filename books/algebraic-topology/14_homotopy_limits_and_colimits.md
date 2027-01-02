# 第十四章　同伦拉回与同伦推出

通常的拉回与推出未必在映射的同伦变换下保持同伦类型。同伦拉回以连接两映射值的路径替代其严格相等条件；同伦推出则可由双映射柱构造。本章建立这两个显式模型，证明满足适当提升性质或同伦延拓性质时与普通拉回、推出的比较，并计算环路空间及同伦纤维的例子。

## 14.1 路径空间的拓扑

对空间 $Z$，令 $Z^I$ 为连续路径的集合，取紧开拓扑。其子基由 $[K,O]=\{\gamma:\gamma(K)\subseteq O\}$ 给出，其中 $K\subseteq I$ 紧，$O\subseteq Z$ 开。

**引理 14.1**　求值 $Z^I\times I\to Z$ 连续。对任意空间 $T$，连续映射 $T\to Z^I$ 与连续映射 $T\times I\to Z$ 由逐点求值互相对应。

**证明**　若 $\gamma(t)\in O$，可取 $t$ 的一个紧区间邻域 $K$，使 $\gamma(K)\subseteq O$。则 $[K,O]\times\operatorname{int}_I K$ 是求值落在 $O$ 中的开邻域，所以求值连续。对 $H:T\times I\to Z$ 连续，若 $H(\{x\}\times K)\subseteq O$，对每个 $t\in K$ 取开矩形 $N_t\times V_t$ 使其像在 $O$。由紧致性选取有限个 $V_t$ 覆盖 $K$，相应 $N_t$ 的交是 $x$ 的开邻域，该邻域中的参数均对应此子基开集内的路径。因此相应的映射 $T\to Z^I$ 连续。反方向直接复合求值映射。

## 14.2 同伦拉回与路径替换

对映射 $f:X\to Z$、$g:Y\to Z$，定义显式的**同伦拉回**为

$$
X\times_Z^h Y=\{(x,\gamma,y):\gamma(0)=f(x),\ \gamma(1)=g(y)\}\subset X\times Z^I\times Y.
$$

由引理 14.1，从 $T$ 到该空间的连续映射等价于 $T\to X$、$T\to Y$ 及两个至 $Z$ 的复合映射之间的同伦。普通拉回经常值路径自然映入同伦拉回。

**命题 14.2（改动一支映射的同伦）**　若 $\lambda:X\times I\to Z$ 是从 $f_0$ 到 $f_1$ 的同伦，固定 $g:Y\to Z$，则相应的两个同伦拉回同伦等价。

**证明**　记 $\lambda_x(t)=\lambda(x,t)$。从 $f_0$ 对应的模型到 $f_1$ 对应的模型取

$$
(x,\gamma,y)\longmapsto (x,\bar\lambda_x*\gamma,y),
$$

反方向在路径前接 $\lambda_x$。前接的联合连续性由引理 14.1 与两半区间上的粘贴得到；端点条件正好把旧的起点 $f_0(x)$ 换为 $f_1(x)$。其中一个复合对应的路径为 $\lambda_x*(\bar\lambda_x*\gamma)$。由分段线性参数变换，将其同伦于 $(\lambda_x*\bar\lambda_x)*\gamma$，再以

$$
(t,s)\longmapsto\lambda_x\big((1-s)(1-|2t-1|)\big)
$$

将前段收缩为常值路径。最后通过参数变换消去常值路径段。每一步的路径公式联合连续，且首尾不动，故由引理 14.1 诱导同伦拉回上的同伦。另一个复合使用 $\bar\lambda_x$ 的同样收缩，故两个映射互为同伦逆映射。

为将同伦拉回表示为普通拉回，取

$$
P_f=\{(x,\gamma):\gamma(0)=f(x)\},\qquad p_f(x,\gamma)=\gamma(1).
$$

有 $X\to P_f$，$x\mapsto(x,c_{f(x)})$，后接 $p_f$ 即 $f$。

**命题 14.3（映射路径替换）**　常值路径包含映射 $X\to P_f$ 是同伦等价，$p_f$ 对每个空间都有同伦提升性质。普通拉回 $P_f\times_Z Y$ 等于上式的同伦拉回。

**证明**　第一项由 $(x,\gamma)\mapsto x$ 及变形 $\gamma(s)\mapsto\gamma((1-t)s)$ 给出，它固定常值路径。给定参数空间 $T$、$H:T\times I\to Z$，以及初始提升 $(x_a,\gamma_a)$ 随 $a\in T$ 连续变化，且 $\gamma_a(1)=H(a,0)$，令

$$
\gamma_{a,t}(s)=
\begin{cases}
\gamma_a((1+t)s),&(1+t)s\le1,\\
H(a,(1+t)s-1),&(1+t)s\ge1.
\end{cases}
$$

由端点条件，两公式在接缝一致。粘贴引理与引理 14.1 给出 $(a,t)\mapsto(x_a,\gamma_{a,t})$ 的连续性。它在 $t=0$ 等于给定初始提升，且投影到 $H(a,t)$。最后一项直接由 $p_f(x,\gamma)=g(y)$ 的等式得到。

**推论 14.4**　若 $f:X\to Z$ 对每个参数空间都有同伦提升性质，则普通拉回 $X\times_ZY\to X\times_Z^hY$ 是同伦等价。

**证明**　取 $X\times_Z^hY$ 自身为参数空间，利用同伦提升性质，由 $x$ 出发提升每条 $\gamma$，由此获得连续依赖于参数的路径提升 $\tilde\gamma$。取提升的终点给出映射 $(x,\gamma,y)\mapsto(\tilde\gamma(1),y)$ 到普通拉回。与常值包含复合时，即使常值路径的提升并非常值路径，其提升始终在同一纤维内。因此在普通拉回上沿该提升路径即可构造与恒等映射的同伦。对反向复合，随 $t$ 将 $(x,\gamma,y)$ 变成

$$
\big(\tilde\gamma(t),\ s\mapsto\gamma(t+(1-t)s),\ y\big),
$$

当 $t=1$ 时为所选映射与常值路径包含映射的复合。连续性由引理 14.1 给出，故两向互为同伦逆映射。

**命题 14.5（Serre 纤维化的拉回比较）**　若 $f:X\to Z$ 为 Serre 纤维化，则常值包含 $J:X\times_ZY\to X\times_Z^hY$ 是弱同伦等价。

**证明**　先看 $\pi_n$，取以普通拉回的一点为基点。一个取值于同伦拉回的保基点立方体映射由 $a\mapsto(x_a,\gamma_a,y_a)$ 给出。由引理 14.1，$(a,t)\mapsto\gamma_a(t)$ 连续。沿参数立方体应用相对提升引理 10.2，初值为 $x_a$，在参数立方体边界取常值提升。用推论 14.4 中的余下路径公式，其中参数空间取为上述立方体，得到固定边界的同伦，其末态取值于普通拉回。故诱导的同伦群同态为满射。

若普通拉回中的两个保基点立方体映射在同伦拉回中相对边界同伦，可将同伦的参数空间写为 $I^{n+1}$。在边界上，初末端立方体与固定的侧边界都位于普通拉回，因而其路径常值。对该参数立方体应用相对提升，边界始终采用常值提升。在提升终点取 $(\tilde\gamma_a(1),y_a)$，得到普通拉回中的同伦，端点与侧面都保持给定。故在 $\pi_n$ 上也为单射。对道路分支，满性用单点参数，单性用区间参数并固定端点，得到相同的满性和单性。证得弱同伦等价。

若 $X=Y=*$，两个映射取同一基点 $z$，则同伦拉回是基于 $z$ 的环路空间 $\Omega Z$。道路连通分支集合自然对应于 $\pi_1(Z,z)$，因为环路空间中的路径对应于端点固定的环路同伦。对 $n\ge1$，对立方体映射使用引理 14.1，带基点映射 $I^n\to\Omega Z$ 等价于 $I^{n+1}\to Z$ 且在整个边界取 $z$；同伦也相容。因此

$$
\pi_n(\Omega Z,c_z)\cong \pi_{n+1}(Z,z).
$$

例如圆上两个基点映射的普通拉回只有一点，同伦拉回的道路分支以 $\mathbb Z$ 编号。

对带基点映射 $f:(X,x_0)\to(Z,z_0)$，取 $Y=\{z_0\}$ 的同伦拉回，称为 $f$ 的同伦纤维。它是 $p_f$ 在 $z_0$ 的普通纤维，而 $P_f$ 与 $X$ 同伦等价。故第 10.3 节的纤维长正合列可把 $X\xrightarrow f Z$ 接在同伦纤维后面。以度数 $m$ 的圆自映射为例，$\pi_1(P_f)\to\pi_1(S^1)$ 为乘 $m$。总空间道路连通，故 $\pi_1(S^1)=\mathbb Z$ 通过提升在同伦纤维的分支上传递，基点分支的稳定子为 $m\mathbb Z$。所以分支由 $\mathbb Z/m\mathbb Z$ 标记，$m=0$ 时即为 $\mathbb Z$。基点分支的基本群同构于 $\ker(m:\mathbb Z\to\mathbb Z)$，因为 $\pi_2(S^1)=0$；更高正次同伦群也由长列为零。

## 14.3 同伦推出与双映射柱

对 $i:A\to X$ 和 $g:A\to Y$，同伦推出允许两附着映射的复合通过指定同伦相容。定义**同伦推出**的双映射柱模型

$$
M=\big(X\amalg(A\times I)\amalg Y\big)/
\big((a,0)\sim i(a),\ (a,1)\sim g(a)\big).
$$

从 $M$ 到空间 $T$ 的映射等价于两个连续映射 $X\to T$、$Y\to T$ 及它们沿 $A$ 的两个复合映射之间的同伦。这是商拓扑的性质。将各柱线压缩为一点得到普通推出 $Q=X\cup_A Y$ 与连续映射 $q:M\to Q$。

**命题 14.6**　若 $i:A\hookrightarrow X$ 是有同伦延拓性质的包含，则 $q$ 是同伦等价。

**证明**　设 $j_X,j_Y$ 为从 $X,Y$ 到 $M$ 的自然映射。双映射柱给出 $A$ 上从 $j_X i$ 到 $j_Yg$ 的同伦。用同伦延拓性质从初值 $j_X$ 延拓为 $H:X\times I\to M$。在 $t=1$，$H_1 i=j_Yg$，所以 $H_1$ 与 $j_Y$ 诱导映射 $s:Q\to M$。

在 $Q$ 中，$qH(i(a),t)$ 恒为同一粘合点，因此 $qH$ 与 $Y$ 上的恒定同伦粘合，给出从 $\operatorname{id}_Q$ 到 $qs$ 的同伦。反方向，在 $X$ 上用 $H$，在 $Y$ 上固定，在柱上用 $[a,u]\mapsto[a,(1-t)u+t]$。两端与其余两部分的定义相容，在 $t=1$ 整条柱线都被送到 $j_Yg(a)$，这给出 $\operatorname{id}_M\simeq sq$。这两次粘贴所得同伦的联合连续性由引理 1.3 给出。

对于由 $S^0$ 到两个单点的唯一映射，普通推出为单点，而双映射柱为两条边具有共同端点的图 $G_2$，同胚于圆。上述同伦替换由模型范畴或 $\infty$-范畴中的同伦极限与余极限统一表述。本章的拉回模型先以路径空间替换一支映射，再取普通拉回；推出模型则以双映射柱显式表示附着映射之间的同伦关系。 [Math Library《范畴论》第 18 章](https://github.com/glenzli/math-library/blob/0decbf8f465562ab9b288fe4ae53bd0e64c90e66/books/category-theory/18_limits_adjunctions_in_infinity_categories.md)

## 练习

<div data-mb-exercise="homotopy-pullback-omega-sphere">

**练习 14.1**　取 $*\to S^2\gets *$，两张映射皆取同一基点。计算它的同伦拉回在常值路径处的基本群。

</div>

<div data-mb-exercise="homotopy-pushout-sphere">

**练习 14.2**　对 $n\ge1$，证明 $*\gets S^{n-1}\to *$ 的双映射柱同胚于 $S^n$。可使用 $(x,t)\mapsto (\sin(\pi t)x,\cos(\pi t))$。

</div>

[查看第十四章解答](SOLUTIONS.md#第十四章)
