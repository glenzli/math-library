# 第六章　李群同态、覆盖与齐性空间

让平面转角 $\theta$ 变成 $2\theta$，是旋转群到自身的同态。它在单位元附近看起来只是把速度乘以二；放眼整个圆，却有两个元素都被送到单位元。反过来，把速度乘以一半当然也是一维线性映射，那么为什么不能对每个旋转取一半的转角？原来的 $0$ 和 $2\pi$ 表示同一个旋转，取半后却成了两个旋转。要分清这两种现象，我们得同时追踪群内曲线的初速度、曲线何时回到起点，以及一个局部同构怎样绕满整个群。

## 6.1 先测初速度，再看整条单参数子群

前四节的 $G,H$ 都是第五章意义下的有限维矩阵李群，复矩阵空间视为实空间。分别记其单位元为 $e_G,e_H$，单位切空间为 $\mathfrak g,\mathfrak h$。李群同态是既光滑又保持群乘法的映射 $\phi:G\to H$；它在单位元的微分记为 $D\phi=(d\phi)_{e_G}:\mathfrak g\to\mathfrak h$。

以下用到指数曲线 $e^{tX}$ 留在 $G$ 内的事实。第四章 4.2 节已经在实矩阵情形证明它；对于复矩阵，把 $A=B+\mathrm i C$ 写成实块矩阵 $\left(\begin{smallmatrix}B&-C\\C&B\end{smallmatrix}\right)$。这个实线性嵌入保持单位元、矩阵乘法和幂级数，又把嵌入李群送成嵌入李群，故可以在该实矩阵模型中直接应用同一论证。

**定理 6.1（同态与指数、括号相容）。** 对任意 $g\in G$、$X,Y\in\mathfrak g$ 以及 $t\in\mathbb R$，有
$$
\begin{aligned}
(d\phi)_g(gX)&=\phi(g)D\phi(X),\\
\phi(e^{tX})&=e^{tD\phi(X)},\\
D\phi([X,Y])&=[D\phi(X),D\phi(Y)].
\end{aligned}
$$

**证明。** $\phi\circ L_g=L_{\phi(g)}\circ\phi$；在 $e_G$ 处求导，再用第五章命题 5.2 的平移公式，得到第一式。曲线 $t\mapsto\phi(e^{tX})$ 是 $H$ 中的单参数子群，初速度为 $D\phi(X)$。第三章命题 3.6 保证初速度决定整条曲线，给出第二式；如果用复矩阵，其证明可在上面的实块模型中使用。

对等式 $\phi(g\,e^{sY}g^{-1})=\phi(g)\phi(e^{sY})\phi(g)^{-1}$ 在 $s=0$ 求导，得
$$
D\phi(gYg^{-1})=\phi(g)D\phi(Y)\phi(g)^{-1}.
$$
再令 $g=e^{tX}$，由第二式替换右边的 $\phi(g)$。最后在 $t=0$ 求导，左边是 $D\phi(XY-YX)$，右边是 $D\phi(X)D\phi(Y)-D\phi(Y)D\phi(X)$。于是 $D\phi$ 保持括号。这个论证没有假设 $\phi$ 单射或满射。

## 6.2 连通群由单位元附近生成

**命题 6.2（指数给出单位元的局部坐标）。** 存在 $\mathfrak g$ 中包含 $0$ 的开球 $B$，使 $X\mapsto e^X$ 从 $B$ 到 $G$ 的某个单位元开邻域是微分同胚。单位元的连通分支 $G^0$ 由这个邻域生成。

**证明。** 矩阵指数关于矩阵 $X$ 光滑。具体来说，在任意有界球内，第 $k$ 项 $X^k/k!$ 的 $r$ 阶导数由至多 $k(k-1)\cdots(k-r+1)$ 个乘积给出，对各方向的作用范数由 $R^{k-r}/(k-r)!$ 控制，其中 $R$ 是球上范数上界，$k\ge r$；低于 $r$ 次的项导数为零。因此任意固定阶的导数都能逐项取且在有界球上一致收敛。在 $0$ 处的微分就是恒等映射，因为一次项为 $X$，高次项一阶导数均为零。指数取值于嵌入的 $G$，所以也是到 $G$ 的光滑映射。逆函数定理给出局部同胚及光滑逆，取足够小的开球得第一结论。

令 $U=\exp(B)$，它因 $B$ 对称而满足 $U^{-1}=U$。由 $U$ 生成的子群 $K$ 是包含 $e_G$ 的开集（它是 $kU$ 对 $k\in K$ 的并），其他陪集也开，所以 $K$ 亦闭。于是 $G^0\subseteq K$。另一方面，$U$ 中的每个元素 $e^X$ 都可由路径 $t\mapsto e^{tX}$ 连回单位元。有限个这样的元素相乘，也可以把对应路径逐点相乘而连回单位元，故 $K\subseteq G^0$。

**推论 6.3（连通时，微分决定同态）。** 若 $\phi,\psi:G\to H$ 是李群同态且 $D\phi=D\psi$，则二者在 $G^0$ 上相同。特别地，若 $G$ 连通，它们完全相同。

**证明。** 由定理 6.1，二者在 $\exp(B)$ 上相同，因而在它生成的 $G^0$ 上相同，应用命题 6.2。

**例题 6.4（圆上的微分不能随便选）。** 记 $R(\theta)$ 为平面逆时针转过 $\theta$ 的矩阵，$J=R'(0)$。若 $\phi:\mathrm{SO}(2)\to\mathrm{SO}(2)$ 是李群同态，写 $D\phi(J)=aJ$。由于 $R(\theta)=e^{\theta J}$，定理 6.1 给出 $\phi(R(\theta))=R(a\theta)$。而 $R(2\pi)=e_G$，故 $R(2\pi a)=e_H$，即 $a\in\mathbb Z$。反过来，整数 $a$ 的映射 $R\mapsto R^a$ 是光滑同态，具有这一微分。若 $a\ne0$，它的核有 $|a|$ 点；若 $a=0$，它是常值。任意实线性映射 $\mathbb RJ\to\mathbb RJ$ 都保持零括号，但其中只有整数倍可作为这个圆上的同态微分。

## 6.3 微分的秩怎样约束核与像

这里用到有限维常秩定理。若无边界光滑流形之间的光滑映射在一个邻域上恒有秩 $r$，则在该邻域内任一点附近可以选取源、目标坐标，使映射写成 $(x_1,\ldots,x_m)\mapsto(x_1,\ldots,x_r,0,\ldots,0)$。这给出纤维的切片坐标，也会用来判断后面的轨道映射能否取得局部截面。[Lee《Introduction to Smooth Manifolds》第 2 版，定理 4.12](https://doi.org/10.1007/978-1-4419-9982-5_4)

**命题 6.5（核与恒定秩）。** 令 $\phi:G\to H$ 为李群同态。它在每一点的微分秩都是 $\operatorname{rank}D\phi$；其核是闭的嵌入李子群，且 $T_{e_G}\ker\phi=\ker D\phi$。若 $D\phi$ 单射，则 $\ker\phi$ 是离散子群；若另外 $G$ 连通，则这个离散核包含在 $G$ 的中心。若 $D\phi$ 满射，则 $\phi(G)$ 是 $H$ 的开子群；若另外 $H$ 连通，则 $\phi$ 满射。

**证明。** 定理 6.1 的第一式表示 $(d\phi)_g$ 是 $D\phi$ 前后各复合一个可逆的平移微分，所以秩不变。核是闭点 $\{e_H\}$ 的逆像，且是正规子群。由常秩定理，每个核中点附近可选源、目标坐标，使 $\phi$ 成为保留前 $r$ 个坐标、其余目标坐标恒零的映射；核就在源坐标中由前 $r$ 个坐标为零切出。在这一局部模型中，纤维切空间正是微分的核。限制乘法与求逆到这个嵌入子流形仍光滑，因此得到李子群。

若 $D\phi$ 单射，则上述纤维局部是单点，故核离散。对于 $k\in\ker\phi$，共轭映射 $g\mapsto gkg^{-1}$ 连续且取值于该离散核；若 $G$ 连通，其像只能是一个点，由 $g=e_G$ 知这点是 $k$，故 $k$ 居于中心。若 $D\phi$ 满射，常秩坐标又说明单位元的某个邻域映到包含目标单位元开邻域的集合。像是子群，把此开邻域平移便使它成为开子群。开子群的其他陪集也开，所以在连通的 $H$ 里它必须是整个 $H$。

**反例 6.6（像不一定是嵌入李子群）。** 通过 $t\mapsto\left(\begin{smallmatrix}1&t\\0&1\end{smallmatrix}\right)$ 将 $(\mathbb R,+)$ 视为矩阵李群。对无理数 $\alpha$，令
$$
\phi_\alpha(t)=\bigl(R(t),R(\alpha t)\bigr)\in \mathrm{SO}(2)\times\mathrm{SO}(2).
$$
它单射，微分也单射，但像在环面中稠密而不等于整个环面。

**证明。** 若两个分量同时为单位元，$t=2\pi n$ 且 $\alpha n\in\mathbb Z$，无理性迫使 $n=0$。微分的第一分量已经是单射。固定第一分量 $R(\theta)$ 后，像中该纤维的第二分量恰取 $R(\alpha\theta+2\pi n\alpha)$，仅可数多个，故像不是整个环面。另一方面，这些第二分量在圆上稠密。为验证这一点，将 $0,\alpha,\ldots,N\alpha$ 的小数部分放进 $N$ 个等长区间。两项同区间，按需要交换差的次序，得到 $\delta=m\alpha-\ell$ 满足 $0<\delta<1/N$，其中 $m,\ell$ 为整数。任给 $u\in[0,1)$，取非负整数 $j$ 使 $j\delta\le u<(j+1)\delta$；此时 $j\delta<1$，也是 $jm\alpha$ 的小数部分。随着 $N$ 增大，这些点能任意逼近 $u$，所以每个固定第一分量的纤维中都稠密。若像是嵌入子流形，低维的局部平面不可能在坐标开图中稠密；与环面同维又会使它成为开子群，因环面连通而等于整个环面。二者都矛盾。

## 6.4 何时局部同构拼成一个覆盖

**定义 6.7（覆盖映射）。** 满射 $p:E\to B$ 若使每个底面点都有开邻域 $V$，其原像分成若干互不相交的开集，且 $p$ 在每一份上都同胚地映到 $V$，则称为覆盖映射。对于这里的光滑群同态，每一份上的同胚还会是微分同胚。

**定理 6.8（同构微分与覆盖）。** 若李群同态 $\phi:G\to H$ 满射，且 $D\phi$ 是线性同构，则 $\phi$ 是覆盖映射。每个纤维都是 $\ker\phi$ 的陪集，因而核若有 $m$ 个元素，这就是 $m$ 层覆盖。若 $H$ 连通，满射条件可由 $D\phi$ 是同构直接推出。

**证明。** 逆函数定理给出开邻域 $U\ni e_G$、$V\ni e_H$，使 $\phi:U\to V$ 为微分同胚。设 $K=\ker\phi$。若 $g\in\phi^{-1}(V)$，有唯一的 $u\in U$ 满足 $\phi(u)=\phi(g)$，所以 $gu^{-1}\in K$。因此 $\phi^{-1}(V)$ 是各个 $kU$ 的并。若 $ku=k'u'$，则 $\phi(u)=\phi(u')$，从而 $u=u'$、$k=k'$，故这些开集彼此不交。$\phi|_{kU}$ 通过逆左平移识别为 $\phi|_U$。对任意目标点 $h$，用满射取 $g$ 使 $\phi(g)=h$，再把这个分解左平移到 $g\phi^{-1}(V)$ 上，就在 $hV$ 得到同样的各层。整个纤维也是左陪集 $gK$；由于 $K$ 正规，也等于 $Kg$。最后一句由命题 6.5。

例如 $t\mapsto R(t)$ 的核为 $2\pi\mathbb Z$，一小段角度的原像是无穷多份平移。每个角度对应一整个陪集。在下一章的三维旋转中，陪集恰有两个元素。若同态的核有正维，纤维也会变成正维流形，这时需要在纤维横向选取一组坐标。

关于指数和单位元微分的标准表述，可并读 [MIT 18.745 第三讲讲义](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/resources/mit18_745_f20_lec03_pdf/)。

## 6.5 用横切片给陪集作坐标

给一个平面旋转选局部角度，就是从它在实直线上的原像中挑一个代表。对一般李群，先把每个陪集当作一点，再试着让代表随这个点光滑变化。即使子群没有明显的方程，也可以在单位元附近横切子群，取切片与各陪集的交点。

从此处起，设 $G$ 为有限维实李群，流形取 Hausdorff、第二可数且无边界的约定，单位元记为 $e$。设 $H\le G$，令 $G/H=\{gH:g\in G\}$ 是左陪集的集合，$p:G\to G/H$ 是 $g\mapsto gH$。赋予 $G/H$ 商拓扑，即 $U\subseteq G/H$ 开当且仅当 $p^{-1}(U)$ 在 $G$ 中开。这个定义目前只用到拓扑和集合。

**命题 6.9（商拓扑的分离性质）。** 对任意子群 $H\le G$，$p$ 是连续开满射，$G/H$ 第二可数。商空间 Hausdorff 当且仅当 $H$ 在 $G$ 中闭。

**证明。** 连续性和满射性来自定义。若 $A\subseteq G$ 开，则 $p^{-1}(p(A))=AH=\bigcup_{h\in H}Ah$ 开，因为每次右平移都是同胚。故 $p(A)$ 开。若 $(A_j)$ 是 $G$ 的可数拓扑基，则 $(p(A_j))$ 是商空间的基：对商空间的开集 $U$ 和 $x\in U$，取 $g\in p^{-1}(x)$，再取 $g\in A_j\subseteq p^{-1}(U)$。

当 $H$ 闭时，若 $gH\ne kH$，便有 $g^{-1}k\notin H$。连续映射 $(a,b)\mapsto a^{-1}b$ 使 $(g,k)$ 有一对开邻域 $A\ni g$、$B\ni k$，满足 $a^{-1}b\notin H$ 对每个 $(a,b)\in A\times B$ 成立。于是 $p(A)$ 与 $p(B)$ 是所求的不交开邻域。反过来，若 $G/H$ Hausdorff，单点 $\{eH\}$ 闭，故 $H=p^{-1}(\{eH\})$ 闭。

例如加法群 $\mathbb R$ 的子群 $\mathbb Q$ 正规但稠密。任意非空开集 $A\subseteq\mathbb R$ 都有 $A+\mathbb Q=\mathbb R$，因为对任意 $x\in\mathbb R$，开集 $x-A$ 含有一个有理数。因此 $\mathbb R/\mathbb Q$ 虽有不止一个陪集，非空开集却只有全空间。

**外部输入定理（一般李群的闭子群定理）。** 任一有限维实李群 $G$ 的闭子群 $H$ 在相对拓扑和诱导光滑结构下是嵌入李子群。这里用它取得单位元附近同时适配 $G$ 与 $H$ 的坐标。矩阵李群情形由本书定理 3.13 得到，因为 $G$ 在相应可逆矩阵群中闭，$H$ 在 $G$ 中闭便也在可逆矩阵群中闭。一般李群的嵌入结论采用 Lee 第 2 版定理 20.12（2013 年，第 523 页）。[Lee《Introduction to Smooth Manifolds》第 20 章](https://doi.org/10.1007/978-1-4419-9982-5_20)

**定理 6.10（闭子群商的光滑结构）。** 若 $H\le G$ 闭，则 $G/H$ 有唯一的光滑流形结构使它具有上述商拓扑且 $p$ 是光滑下沉，即在每点的微分满射。其维数为 $\dim G-\dim H$。每个陪集有开邻域 $U$ 和光滑局部截面 $s:U\to G$（$p\circ s=\operatorname{id}_U$）；随之得到微分同胚
$$
U\times H\longrightarrow p^{-1}(U),\qquad (x,h)\longmapsto s(x)h.
$$
此外，令 $\mathfrak g=T_eG$、$\mathfrak h=T_eH$，则 $(dp)_e$ 诱导实线性同构 $\mathfrak g/\mathfrak h\simeq T_{eH}(G/H)$。

**证明。** 令 $r=\dim H$、$d=\dim G-r$。在单位元的嵌入坐标里，$H$ 对应于 $\{0\}\times\mathbb R^r$ 的一块。分别在 $\mathbb R^d\times\{0\}$ 和 $\{0\}\times\mathbb R^r$ 上限制逆坐标，得到参数化 $\sigma:A\to G$ 和 $\eta:B\to H$，其中 $A,B$ 是各自原点的开邻域，$\sigma(0)=\eta(0)=e$。零维坐标的开邻域取单点。考虑
$$
\Phi:A\times B\longrightarrow G,\qquad (a,b)\longmapsto \sigma(a)\eta(b).
$$
设 $m:G\times G\to G$ 是乘法。由 $m(g,e)=g$ 和 $m(e,h)=h$，$(dm)_{(e,e)}$ 将 $(X,0)$ 送到 $X$，将 $(0,Y)$ 送到 $Y$，其中 $X,Y\in T_eG$。微分的线性给出 $(dm)_{(e,e)}(X,Y)=X+Y$。所以链式法则给出 $(d\Phi)_{(0,0)}(u,v)=(d\sigma)_0u+(d\eta)_0v$，其中 $(d\eta)_0v$ 经嵌入 $H\hookrightarrow G$ 视为 $T_eG$ 的向量。两项是互补的方向，故微分可逆。用《数学分析》第十二章定理 12.2 的有限维逆函数定理，缩小 $A,B$ 后，$\Phi$ 是到 $e$ 的开邻域 $\Omega$ 的微分同胚。

同一陪集可能在 $G$ 的远处再与切片相遇，故还须检查缩小后的代表在 $A$ 内唯一。由于 $\eta(B)$ 在 $H$ 中相对开，可取 $e$ 的环境开邻域 $W$，使 $W\cap H\subseteq\eta(B)$。进一步缩小 $A$，使 $\sigma(a)^{-1}\sigma(a')\in W$ 对所有 $a,a'\in A$ 成立。这来自该映射在 $(0,0)$ 处的连续性，缩小后的 $\Omega=\Phi(A\times B)$ 仍开。这时若 $\sigma(a)H=\sigma(a')H$，就有 $\sigma(a)^{-1}\sigma(a')=\eta(b)$，其中 $b\in B$。于是 $\Phi(a,b)=\Phi(a',0)$，局部逆的单射性给出 $a=a'$。

对每个 $g\in G$，令 $U_g=p(g\Omega)$，它按命题 6.9 开。映射 $\theta_g:A\to U_g$、$a\mapsto p(g\sigma(a))$ 连续且双射：$\Phi$ 的第二个因子留在 $H$ 中，而第一个因子已经给出唯一代表。若 $A'\subset A$ 开，$\theta_g(A')=p(g\Phi(A'\times B))$ 也开，因此 $\theta_g$ 是同胚。定义
$$
\Psi_g:A\times H\longrightarrow p^{-1}(U_g),\qquad (a,h)\longmapsto g\sigma(a)h .
$$
唯一代表给出双射。对每个 $h_0\in H$，在开集 $A\times\eta(B)h_0$ 上，此映射在 $b$ 坐标中写成 $(a,b)\mapsto g\Phi(a,b)h_0$，是到开集 $g\Omega h_0$ 的微分同胚。这些开集覆盖定义域和目标，故 $\Psi_g$ 是微分同胚。这个判断只用了 $G$ 与 $H$ 的光滑结构。

对商上的两个重叠坐标，换图是 $a\mapsto \operatorname{pr}_1\Psi_{g'}^{-1}(g\sigma(a))$，其中 $a$ 取遍 $\theta_g^{-1}(U_g\cap U_{g'})$。因为这一处的 $g\sigma(a)$ 属于 $p^{-1}(U_{g'})$，公式有定义并且光滑。交换 $g,g'$ 也得到光滑的逆换图。由命题 6.9，得到 Hausdorff、第二可数的光滑流形。在这些坐标中 $p\circ\Psi_g=\theta_g\circ\operatorname{pr}_1$，所以 $p$ 是下沉，截面由 $s_g(\theta_g(a))=g\sigma(a)$ 给出，且 $\Psi_g$ 就是所述局部积。取 $g=e$ 的坐标可见 $\ker(dp)_e=T_eH$，从而得到切空间同构。

对任意光滑流形 $M$，集合映射 $F:G/H\to M$ 光滑当且仅当 $F\circ p$ 光滑。充分性来自局部等式 $F|_{U_g}=(F\circ p)\circ s_g$，必要性来自复合。若同一商拓扑上还有另一光滑结构使 $p$ 成为下沉，常秩坐标也给出那个结构下的局部截面：把投影舍去的坐标固定为零即可。两套结构因而都满足这一判据。对两方向的恒等映射用判据，得到两者互为光滑逆，从而证明唯一性。

左乘作用
$$
G\times G/H\longrightarrow G/H,\qquad (a,gH)\longmapsto agH
$$
与代表元无关，并满足群作用律。在 $G\times U_g$ 上写成 $(a,x)\mapsto p(a\,s_g(x))$，就看出它光滑。每个点都可由 $eH$ 左乘到达，而固定 $eH$ 的元素恰是 $H$。

## 6.6 从一个点的稳定子找回整个空间

设 $M$ 是非空的有限维实光滑流形，仍取 Hausdorff、第二可数且无边界。光滑左作用是光滑映射 $G\times M\to M$，写作 $(a,y)\mapsto a\cdot y$，满足 $e\cdot y=y$ 及 $(ab)\cdot y=a\cdot(b\cdot y)$。若任意两点间都能由某个 $a\in G$ 搬运，就称作用传递，此时称 $M$ 为 $G$ 的齐性空间。

**定理 6.11（传递作用产生的商）。** 设 $G$ 光滑且传递地作用在 $M$ 上。对任意 $x\in M$，稳定子 $H=\{g\in G:g\cdot x=x\}$ 是闭子群，且
$$
G/H\longrightarrow M,\qquad gH\longmapsto g\cdot x
$$
是与 $G$ 作用相容的微分同胚。

**证明。** 记轨道映射 $F:G\to M$、$g\mapsto g\cdot x$。由于 $\{x\}$ 闭，$H=F^{-1}(\{x\})$ 闭，群作用律给出子群性质。两元素送到同一点恰好相差一个右边的稳定子元素，即 $F(g)=F(k)$ 当且仅当 $g^{-1}k\in H$。传递性给满射，于是 $F$ 诱导双射 $\overline F:G/H\to M$，定理 6.10 的截面判据给出它的光滑性。

为了使逆也光滑，需要知道 $F$ 有局部截面。对任意 $a\in G$，$F\circ L_a=(a\cdot-)\circ F$，而两侧用于平移的映射都是微分同胚。因此 $F$ 的秩处处相同。若这个秩小于 $\dim M$，常秩坐标会把每个足够小的源坐标域的像送入一个低维坐标切片。对 $G$ 中每点，可在这样的源坐标域内取一个紧的闭坐标球，且其内部含该点。由第二可数性，从这些内部取可数子覆盖，相应闭球记为 $K_1,K_2,\ldots$。每个 $F(K_j)$ 都紧，因 $M$ Hausdorff 而闭，且因处于低维切片而内部为空。它们无法覆盖 $M$。确实，可在任一非空目标坐标域中逐次选嵌套的非空闭球，使第 $j$ 个球包含于前一个的内部并避开 $F(K_j)$；紧性保证交集中有一点避开全部 $F(K_j)$。这与 $F$ 满射矛盾。

故 $F$ 是下沉，常秩坐标给出每个目标点附近的局部光滑截面 $t$。因为 $F\circ t$ 为恒等，在该邻域上有 $\overline F^{-1}=p\circ t$。所以 $\overline F^{-1}$ 光滑。与作用相容来自 $(ag)\cdot x=a\cdot(g\cdot x)$。

## 6.7 何时可以相乘两个陪集

齐性空间的左乘作用允许用群元素搬动任意陪集。如果只拿到两个陪集，想把各自的代表相乘，就需保证更换其中一个代表也能得到相同的结果。

**定理 6.12（闭正规子群的商李群）。** 设 $H\le G$ 闭。公式 $(gH)(kH)=gkH$ 良定义当且仅当 $H$ 正规。此时定理 6.10 的光滑结构使 $G/H$ 成为李群，$p$ 是满射李群同态。任何把 $H$ 送到单位元的李群同态 $f:G\to K$ 都唯一分解为 $\overline f\circ p$，其中 $\overline f:G/H\to K$ 是李群同态。若 $f$ 满射且 $H=\ker f$，则 $\overline f$ 是李群同构。

**证明。** 若 $H$ 正规，对 $h,h'\in H$，$(gh)(kh')=gk(k^{-1}hk)h'$，最后两个因子都在 $H$。这保证良定义。反过来，若乘积良定义，$hH=eH$ 蕴含 $hgH=gH$，故 $g^{-1}hg\in H$ 对任意 $g\in G,h\in H$ 成立。以 $g^{-1}$ 替换 $g$ 得到反向包含，所以 $g^{-1}Hg=H$。当公式良定义时，结合律由代表元的结合律给出，单位元为 $eH$，$g^{-1}H$ 是 $gH$ 的逆元。

在局部截面 $s,t$ 的定义域上，乘积写成 $(u,v)\mapsto p(s(u)t(v))$，逆元写成 $u\mapsto p(s(u)^{-1})$，因此都光滑。若 $f$ 把 $H$ 送到单位元，它在每个陪集上取常值，降到唯一的集合映射 $\overline f$。乘积公式使 $\overline f$ 保持群运算，定理 6.10 的截面判据令它光滑。若 $f$ 满射且 $H=\ker f$，让 $G$ 通过 $(g,k)\mapsto f(g)k$ 光滑地作用在 $K$ 上。这个作用传递，单位元的稳定子正是 $H$，故定理 6.11 给出 $\overline f$ 的光滑逆。

对正规 $H$，定理 6.10 的切空间同构还是李代数同构。在一般实李群上也可按第五章将 $X\in\mathfrak g$ 左移，得到左不变场 $X^L$。因为向量场的括号是对函数的两次求导之差，左平移保持该括号，所以 $[X^L,Y^L]$ 仍左不变，其单位元值定义 $[X,Y]$。令 $\overline X=(dp)_eX$，由 $p\circ L_g=L_{p(g)}\circ p$ 求导可知 $X^L$ 在每点被 $dp$ 送到 $\overline X^L$。对商上的任意局部光滑函数 $u$，链式法则给出 $X^L(u\circ p)=(\overline X^L u)\circ p$，对 $Y$ 亦然。交换两次求导得到 $[X^L,Y^L](u\circ p)=([\overline X^L,\overline Y^L]u)\circ p$。在单位元用局部坐标函数测出所有分量，故 $(dp)_e$ 保持李括号。它满射且核为 $\mathfrak h$，所以 $\mathfrak h$ 是理想，且 $T_{eH}(G/H)$ 的括号就是 $\mathfrak g/\mathfrak h$ 的商括号。

**例题 6.13（球面的陪集与显式截面）。** 让 $\mathrm{SO}(3)$ 通过矩阵乘法作用在单位球面 $S^2\subset\mathbb R^3$ 上。求标准基向量 $e_3$ 的稳定子，在 $e_3$ 附近为轨道映射写一个截面，并判断陪集的乘法能否下降。

**解。** 将任意 $x\in S^2$ 补成正定向正交基的第三向量，便有旋转矩阵把 $e_3$ 送到 $x$，故作用传递。固定 $e_3$ 的旋转恰在其正交平面上作二维旋转，所以稳定子为 $H=\{\operatorname{diag}(R,1):R\in\mathrm{SO}(2)\}$。定理 6.11 将 $gH$ 与 $ge_3$ 一一光滑对应。若 $|x\cdot e_1|<1$，取
$$
u=\frac{e_1-(e_1\cdot x)x}{\sqrt{1-(e_1\cdot x)^2}},
\qquad v=x\times u,\qquad s(x)=(u\ \ v\ \ x).
$$
$u$ 与 $x$ 正交且长度为一，$u\times v=x$，故三列为正定向正交基。这个公式光滑，且 $s(x)e_3=x$，所以确实选出了局部代表。现在取 $g\in\mathrm{SO}(3)$ 使 $ge_3=e_1$，再取 $h\in H$ 使 $he_1=e_2$。则 $gH$ 与 $hgH$ 对应球面上两个不同的点。试图让 $H$ 与 $gH$ 相乘时，选代表 $e$ 或 $h$ 就得到这两个不同结果。

**例题 6.14（正仿射群的伸缩商）。** 在 $G=\{\left(\begin{smallmatrix}a&b\\0&1\end{smallmatrix}\right):a>0,\ b\in\mathbb R\}$ 中除去平移子群 $N$。

**解。** 记群元素为 $(a,b)$，则 $(a,b)(c,d)=(ac,b+ad)$。投影 $f(a,b)=a$ 是到乘法群 $\mathbb R_{>0}$ 的满射光滑同态，核为 $N=\{(1,b):b\in\mathbb R\}$。因此 $N$ 闭且正规，$G/N$ 与 $\mathbb R_{>0}$ 李群同构。同一个 $a$ 的任意两个元素 $(a,b),(a,b')$ 在同一陪集，因为 $(a,b)(1,(b'-b)/a)=(a,b')$。每个陪集可取代表 $(a,0)$，它随 $a$ 光滑变化，给出全局截面。单位元切空间的投影把 $\left(\begin{smallmatrix}u&v\\0&0\end{smallmatrix}\right)$ 送到 $u$，被除去的是平移速度 $v$。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 设 $n\ge1$，$\mathrm{GL}_n^+(\mathbb R)$ 为行列式为正的可逆矩阵群。对 $\det:\mathrm{GL}_n^+(\mathbb R)\to\mathbb R_{>0}$，求单位元微分、核和核的李代数。用定理 6.1 推出 $\det(e^X)=e^{\operatorname{tr}X}$，并说明这里能否直接应用定理 6.8。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 将 $\mathrm{SO}(2)$ 写成单位复数的乘法群 $S^1$。证明每个光滑同态 $S^1\times S^1\to S^1$ 恰形如 $(z,w)\mapsto z^a w^b$，其中 $a,b\in\mathbb Z$。当 $(a,b)\ne(0,0)$ 时，求其核的连通分支数，并说明每个分支的拓扑形状。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 设 $S=\operatorname{diag}(1,-1)$。证明 $\mathrm O(2)\to S^1$ 的光滑同态只有常值 $1$ 和行列式两种；解释为什么两者微分相同却不与推论 6.3 矛盾。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 对 $\Phi:\mathbb R^2\to\mathrm{SO}(2)^2$、$(s,t)\mapsto(R(2s+t),R(3t))$，求微分及核的两条格基向量。证明它是覆盖；若将源平面再按 $2\pi\mathbb Z^2$ 取商成为环面，所诱导的覆盖有多少层？

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 在第五章的正伸缩和平移群 $g(a,b)=\left(\begin{smallmatrix}a&b\\0&1\end{smallmatrix}\right)$（$a>0$）上，分类所有到加法群 $(\mathbb R,+)$ 的光滑同态。用括号 $[E_{11},E_{12}]=E_{12}$ 限制其微分，再用连通性说明你列出的同态没有遗漏。

</div>

<div data-mb-exercise="ch06-ex06">

**练习 6.6（除去一个格点方向）。** 取加法群 $G=\mathbb R^2$，$H=\{(m,0):m\in\mathbb Z\}$。求 $G/H$ 的一个具体李群模型，在单位陪集附近写出局部截面，并比较 $T_0H$ 和商投影在 $0$ 处的微分。

</div>

<div data-mb-exercise="ch06-ex07">

**练习 6.7（保留第一列）。** 设 $n\ge1$，$G=\mathrm{GL}_n(\mathbb R)$，$H=\{A\in G:Ae_1=e_1\}$，其中 $e_1$ 是第一标准基向量。用第一列把 $G/H$ 识别为一个光滑流形，在第一分量非零的开集上写出截面，求 $T_IH$ 和 $\dim H$。当 $n\ge2$ 时，给出 $H$ 非正规的具体见证。

</div>

<div data-mb-exercise="ch06-ex08">

**练习 6.8（行列式留下的离散商）。** 对 $n\ge1$，证明 $O(n)/\mathrm{SO}(n)$ 是有两个元素的零维李群。写出商投影的一个全局光滑截面，并说明为什么 $T_I O(n)=T_I\mathrm{SO}(n)$。

</div>

<div data-mb-exercise="ch06-ex09">

**练习 6.9（直积里的陪集）。** 对 $i=1,2$，设 $G_i$ 为有限维实李群，$H_i$ 为 $G_i$ 的闭子群。证明
$$
(G_1\times G_2)/(H_1\times H_2)\longrightarrow (G_1/H_1)\times(G_2/H_2),
\qquad (g_1,g_2)(H_1\times H_2)\longmapsto(g_1H_1,g_2H_2)
$$
是微分同胚。若两个 $H_i$ 都正规，证明它是李群同构。

</div>

<div data-mb-exercise="ch06-ex10">

**练习 6.10（两次取商之间的映射）。** 设 $H\subseteq K\subseteq G$ 为闭子群。证明 $F:G/H\to G/K$、$F(gH)=gK$ 是光滑满射下沉。把 $F^{-1}(eK)$ 赋予它作为 $G/H$ 中下沉纤维的嵌入流形结构，证明 $K/H\to F^{-1}(eK)$、$kH\mapsto kH$ 是微分同胚。

</div>
