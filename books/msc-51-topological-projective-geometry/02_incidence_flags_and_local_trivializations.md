# 第二章　关联旗怎样成为圆周丛中的点

固定一个射影点，过它的所有直线组成一束。把这个点在一张仿射图中稍微移动，可以按斜率把原先一束里的直线与新一束里的直线对应起来。斜率坐标会漏掉一个方向，所以需要保留一对齐次参数。这样，同一个对应既能处理竖直方向，也能让我们比较两个坐标图在重叠处给出的参数关系。

## 2.1　同一旗空间的两个投影

沿用[第一章](01_projective_quotients_and_incidence.md)的 $V=\mathbb R^3$、$X=\mathbb P(V)$ 和 $Y=\mathbb P(V^*)$。称一个关联对 $(P,L)$ 为**点线旗**，全部旗组成**关联旗空间**

$$
I=\{([x],[\ell])\in X\times Y\mid \ell(x)=0\}.
$$

赋予 $I$ 子空间拓扑。由第一章的闭性，$I$ 是紧 Hausdorff 空间。两个自然投影

$$
\pi_X:I\to X,\quad (P,L)\mapsto P,\qquad
\pi_Y:I\to Y,\quad (P,L)\mapsto L
$$

连续且满射。确实，任一非零 $x$ 的零化子 $x^\circ=\{\ell\in V^*\mid \ell(x)=0\}$ 是二维空间，含有非零泛函。任一非零 $\ell$ 的核也为二维，含有非零向量。前一个空间的射影化给出 $\pi_X$ 在 $P=[x]$ 处的纤维，后一个给出 $\pi_Y$ 在 $L=[\ell]$ 处的纤维。这也是拓扑上的识别，因为各线性子空间的射影化到相应纤维是从紧空间到 Hausdorff 空间的连续双射。

这里每条纤维都同胚于 $\mathbb{RP}^1=\mathbb P(\mathbb R^2)$，而 $\mathbb{RP}^1$ 本身是一个圆周。具体的同胚写为

$$
[u:v]\longmapsto
\left(\frac{u^2-v^2}{u^2+v^2},\frac{2uv}{u^2+v^2}\right)\in S^1.
$$

它与齐次代表的比例无关，并由商拓扑可知连续。将单位代表 $(u,v)$ 写成复数 $u+iv$，该映射就是取平方。每个单位复数有两个平方根，二者互为相反数，故定义在射影类上的映射双射。源紧、目标 Hausdorff，遂得同胚。

对于一个连续满射 $p:E\to B$，若 $B$ 的每点都有开邻域 $U$，使 $p^{-1}(U)$ 同胚于 $U\times F$，且此同胚把 $p$ 变为投向第一因子的映射，就称 $p$ 是以 $F$ 为纤维的**局部平凡纤维丛**。纤维两两同胚只是逐点性质。要建立局部平凡性，还要让同一份纤维坐标在整个邻域上连续使用。

## 2.2　在一张图里同时解出所有纤维

给点图 $U_i=\{[x]\in X\mid x_i\ne0\}$ 固定代表 $x_i=1$，记 $j,k$ 为其余两个指标，按递增次序排列。关联条件让 $\ell_i$ 可以直接由另两个齐次分量求出。

**定理 2.1（两种局部平凡化）。** 两个投影 $\pi_X,\pi_Y$ 都是以 $\mathbb{RP}^1$ 为纤维的局部平凡纤维丛。对点图 $U_i$ 与线图 $V_i=\{[\ell]\in Y\mid\ell_i\ne0\}$，可分别取平凡化

$$
\begin{aligned}
\Phi_i:\pi_X^{-1}(U_i)&\longrightarrow U_i\times\mathbb{RP}^1,
& (P,[\ell])&\longmapsto (P,[\ell_j:\ell_k]),\\
\Psi_i:\pi_Y^{-1}(V_i)&\longrightarrow V_i\times\mathbb{RP}^1,
& ([x],L)&\longmapsto (L,[x_j:x_k]).
\end{aligned}
$$

**证明。** 在 $\pi_X^{-1}(U_i)$ 中，把 $x$ 归一成 $x_i=1$。关联等式为 $\ell_i=-x_j\ell_j-x_k\ell_k$。若 $\ell_j,\ell_k$ 同时为零，等式也让 $\ell_i=0$，与非零泛函代表矛盾。因此 $\Phi_i$ 良定义。给定 $(P,[u:v])$，以 $\ell_j=u,\ell_k=v,\ell_i=-x_j u-x_k v$ 构造直线类，恰给出 $\Phi_i$ 的逆。若改变 $[u:v]$ 的代表，构造中的三个分量同乘一个非零数。$\Phi_i$ 的纤维坐标可在 $\ell_j\ne0$ 或 $\ell_k\ne0$ 的线图中读出，因而连续。逆映射可在 $u\ne0$、$v\ne0$ 的两张纤维图中分别用连续代表代入线性公式，再取射影类，故也连续。$\Phi_i$ 的第一坐标就是 $\pi_X$。

在 $\pi_Y^{-1}(V_i)$ 中，把线方程归一成 $\ell_i=1$，关联等式变为 $x_i=-\ell_jx_j-\ell_kx_k$，于是 $x_j,x_k$ 不全为零。$\Psi_i$ 的逆指定 $x_j=u,x_k=v,x_i=-\ell_j u-\ell_k v$，从而恢复唯一的射影点。正向用 $x_j\ne0$ 或 $x_k\ne0$ 的点图验证连续性，反向用纤维的两张图代入公式并取射影类，得到连续映射。$\Psi_i$ 的第一坐标为 $\pi_Y$。点图与线图分别覆盖各自的底空间，所以这些同胚给出两个局部平凡纤维丛。$\square$

例如 $P=[1:s:t]$ 时，在它上方的直线可用 $[u:v]$ 参数化为

$$
[\ell_0:\ell_1:\ell_2]=[-su-tv:u:v].
$$

在每个固定的 $[u:v]$ 下，这给出了随 $s,t$ 连续变化的一条直线。取 $[u:v]=[1:0]$ 得 $x_1=sx_0$，取 $[0:1]$ 得 $x_2=tx_0$。两种仿射方向都在同一个纤维参数空间中出现。

## 2.3　重叠图上的参数与点线对偶

在 $U_0\cap U_1$ 上写 $P=[1:s:t]$，其中 $s\ne0$。若在 $\Phi_0$ 中同一条关联直线以 $[u:v]$ 表示，那么在 $\Phi_1$ 中，保留的分量是 $\ell_0,\ell_2$，坐标变换为

$$
[u:v]\longmapsto[-su-tv:v].
$$

这由矩阵 $\begin{pmatrix}-s&-t\\0&1\end{pmatrix}$ 在 $\mathbb{RP}^1$ 上的作用给出，行列式为 $-s\ne0$。一般地，每个 $\Phi_i$ 都在二维零化子上用投影到剩余两个分量作一组可逆线性坐标，因此重叠图上的变换是这些线性坐标转换的射影化。用同样的分量公式可得 $\Psi_i$ 之间的变换。这里的局部参数是对整束直线或整条射影直线的坐标，图之间允许随底点改变参数。

**命题 2.2（对偶交换两个丛投影）。** 定义射影化的欧氏识别 $\delta:X\to Y$ 为 $\delta([x])=[x^\flat]$，其逆为 $\delta^{-1}([\ell])=[\ell^\sharp]$。映射

$$
D:I\to I,\qquad D(P,L)=(\delta^{-1}(L),\delta(P))
$$

是一个自同胚，且 $D^2=\mathrm{id}$。它满足 $\pi_Y D=\delta\pi_X$ 和 $\pi_X D=\delta^{-1}\pi_Y$，从而交换两种纤维丛。

**证明。** 线性同构 $x\mapsto x^\flat$ 和 $\ell\mapsto\ell^\sharp$ 分别保持非零比例关系，因此经商拓扑得到连续的 $\delta,\delta^{-1}$，它们互逆。对一面旗，$x^\flat(\ell^\sharp)=\ell(x)=0$，故交换后仍是旗。$D$ 由两个连续映射和交换因子限制而来，连续且平方为恒等，所以是自同胚。两个投影等式直接由定义计算。$\square$

第一章的连线极限在旗空间里获得了一个自然的位置。顶点 $P$ 固定时，可能的极限连线就是 $\pi_X^{-1}(P)$ 中第二坐标所取出的整束线。对偶地，重合于 $L$ 的两条线的极限交点遍历 $\pi_Y^{-1}(L)$ 中的点。局部平凡化则说明这些选择如何随基点在一个坐标图内共同变化。

## 2.4　习题

<div data-mb-exercise="tpg-flag-coordinate">

**习题 2.1。** 取 $P=[1:2:-1]$。在 $\Phi_0$ 中取纤维参数 $[3:4]$，求对应直线，再把同一面旗的纤维参数写在 $\Phi_1$ 与 $\Psi_2$ 中。用 $\Psi_2$ 的反向公式恢复 $P$。

</div>

<div data-mb-exercise="tpg-triple-transition">

**习题 2.2。** 令 $P=[1:s:t]$，其中 $s,t\ne0$。计算 $\Phi_0\to\Phi_1$、$\Phi_1\to\Phi_2$、$\Phi_2\to\Phi_0$ 的纤维坐标变换，并验证沿这三步依次变换后回到原参数。

</div>

<div data-mb-exercise="tpg-join-section">

**习题 2.3。** 固定一点 $Q\in X$。证明 $P\mapsto(P,j(P,Q))$ 给出 $\pi_X$ 在 $X\setminus\{Q\}$ 上的连续截面，并说明该截面为什么无法连续延伸到 $Q$。再用命题 2.2 写出它在 $\pi_Y$ 对偶丛中对应的截面。

</div>

<div data-mb-exercise="tpg-projective-loop">

**习题 2.4。** 对 $0\le s\le1$，取

$$
x_s=(\cos\pi s,\sin\pi s,0),\qquad
n_s=u(-\sin\pi s,\cos\pi s,0)+v(0,0,1),
$$

其中 $[u:v]\in\mathbb{RP}^1$ 固定。验证 $([x_s],[n_s^\flat])$ 是旗空间中的连续路径，且基点路径 $[x_s]$ 闭合。计算终点与起点的法向参数关系，并求旗路径也闭合的全部 $[u:v]$。

</div>

<div data-mb-exercise="tpg-orthogonal-frames">

**习题 2.5。** 设 $\mathrm{SO}(3)=\{M\in\mathbb R^{3\times3}\mid M^{\mathsf T}M=\mathrm{id},\ \det M=1\}$，赋予欧氏子空间拓扑。令

$$
K=\{\operatorname{diag}(\epsilon_1,\epsilon_2,\epsilon_3)
\mid\epsilon_i\in\{1,-1\},\ \epsilon_1\epsilon_2\epsilon_3=1\}.
$$

若 $M$ 的三列是 $a,b,c$，定义它对应的旗为 $([a],[c^\flat])$。证明这个映射连续满射，且两矩阵给出同一面旗恰当它们相差右乘一个 $K$ 中元素。由此证明商空间 $\mathrm{SO}(3)/K$ 与 $I$ 同胚。

</div>
