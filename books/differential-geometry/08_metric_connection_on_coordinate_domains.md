# 第八章　坐标域内的度量联络

在平面上固定一个极角，沿射线向外走。每到一点，都取极坐标向量 $\partial_\theta$：它表示半径不变、极角以单位速率增加时的速度。这个向量在极坐标基中的分量始终是 $(0,1)$。如果只对这两个分量求导，就会说它沿射线没有变化。可是在直角坐标中，它写成 $(-r\sin\theta,r\cos\theta)$，长度是 $r$，明明随半径一起增长。

问题不在求导算错了，而在于只看分量，漏掉了坐标基本身的变化。那么，给定一个度量，怎样对向量场求导，才能让内积的变化也服从乘积法则？仅凭这一条还不够。我们会给出另一条约束，再看它们如何共同确定坐标基的求导结果。

## 8.1 向量场的求导规则

固定非空开集 $U\subset\mathbb R^n$，其中 $n\ge 1$。也可以把 $U$ 看成一张光滑坐标图的像。沿用前文“切空间”与“微分与切丛”的坐标描述：在光滑坐标 $x^1,\ldots,x^n$ 下，坐标向量 $\partial_i=\partial/\partial x^i$ 在每一点构成切空间的一组基。光滑向量场 $X$ 唯一写成 $\sum_i X^i\partial_i$，且各 $X^i$ 都是光滑函数。对 $f\in C^\infty(U)$，有 $X(f)=\sum_i X^i\partial_i f$。以下坐标下标均从 $1$ 到 $n$。

**定义 8.1（坐标域内的联络）。** 记 $\mathfrak{X}(U)$ 为 $U$ 上光滑向量场的空间。联络是一个实双线性映射
$$
\nabla:\mathfrak{X}(U)\times\mathfrak{X}(U)\longrightarrow\mathfrak{X}(U),
\qquad (X,Y)\longmapsto\nabla_XY,
$$
并且对任意 $X,Y\in\mathfrak{X}(U)$ 和 $f\in C^\infty(U)$，满足
$$
\nabla_{fX}Y=f\nabla_XY,\qquad
\nabla_X(fY)=X(f)Y+f\nabla_XY.
$$

两项的作用不同。第一项指定求导方向，乘上 $f$ 只是把这个方向按点缩放；第二项是被求导的场，乘上 $f$ 就要把 $f$ 自身的变化也算进去。

**命题 8.2（联络的坐标公式）。** 设 $U\subset\mathbb R^n$ 是开集，取其坐标场 $\partial_i$。给定 $U$ 上的联络 $\nabla$，将
$\nabla_{\partial_i}\partial_j=\sum_k\Gamma^k_{ij}\partial_k$
中的光滑函数 $\Gamma^k_{ij}$ 称为联络系数。对任意两个光滑向量场 $X,Y$，有
$$
\nabla_XY
=\sum_k\left(X(Y^k)+\sum_{i,j}X^iY^j\Gamma^k_{ij}\right)\partial_k.
\tag{8.1}
$$
反过来，$U$ 上任意一组光滑函数 $\Gamma^k_{ij}$ 都通过式（8.1）定义唯一一个具有这些系数的联络。

**证明。** 按定义 8.1，把 $Y=\sum_jY^j\partial_j$ 代入，得到
$\nabla_XY=\sum_j X(Y^j)\partial_j+\sum_jY^j\nabla_X\partial_j$。
再用第一项的规则展开 $\nabla_X\partial_j=\sum_i X^i\nabla_{\partial_i}\partial_j$，便得式（8.1）。

反过来，式（8.1）的各项都光滑，且对 $X,Y$ 分别实线性。将 $X$ 换成 $fX$，右边每项都乘以 $f$。将 $Y$ 换成 $fY$，由 $X(fY^k)=X(f)Y^k+fX(Y^k)$，右边除了原式乘以 $f$，还多出 $X(f)Y$。这正是定义 8.1 的两条规则。取 $X=\partial_i$、$Y=\partial_j$，此时 $Y$ 的分量为常数，读出的系数就是给定的 $\Gamma^k_{ij}$。唯一性也由式（8.1）得出。

## 8.2 无挠与度量相容

一般的向量场不像坐标场那样，可以交换求导顺序。为记录这个差别，在 $U$ 上定义括号
$$
[X,Y]=\sum_k\bigl(X(Y^k)-Y(X^k)\bigr)\partial_k.
$$
对每个光滑函数 $f$，有 $[X,Y](f)=X(Y(f))-Y(X(f))$。展开右边，含 $f$ 的二阶偏导的项两两抵消，因为 $f$ 光滑，混合偏导可交换；余下的正是上式作用在 $f$ 上的结果。特别地，$[\partial_i,\partial_j]=0$。

现在给定一个光滑正定度量 $g$。按前文“黎曼度量与曲线长度”的定义，$g_p$ 在每一点 $p$ 都是切空间上的对称正定双线性型。这里用到的光滑性是：矩阵元 $g_{ij}=g(\partial_i,\partial_j)$ 都是 $U$ 上的光滑函数。于是任意两个光滑场的内积 $g(Y,Z)$ 也是光滑函数，可以沿 $X$ 求导。

**定义 8.3（无挠与度量相容）。** 设 $\nabla$ 是 $U$ 上的联络。若对任意光滑向量场 $X,Y$，都有
$$
\nabla_XY-\nabla_YX=[X,Y],
$$
就称 $\nabla$ **无挠**。若对任意光滑向量场 $X,Y,Z$，都有
$$
X\bigl(g(Y,Z)\bigr)=g(\nabla_XY,Z)+g(Y,\nabla_XZ),
$$
就称 $\nabla$ **与 $g$ 相容**。

无挠不是要求 $\nabla_XY=\nabla_YX$，而是要求两者之差恰好等于括号。相容也不是要求所有长度都不变。取 $Z=Y$，它说的是 $X(g(Y,Y))=2g(\nabla_XY,Y)$：场的长度平方若在变化，这个变化必须能从联络的求导结果中读出。

**命题 8.4（两条约束的分量形式）。** 设 $U\subset\mathbb R^n$ 是开集，$\nabla$ 是其上的联络，$g$ 是光滑正定度量。记
$$
A_{ijk}=g(\nabla_{\partial_i}\partial_j,\partial_k)
       =\sum_\ell\Gamma^\ell_{ij}g_{\ell k}.
$$
则 $\nabla$ 无挠当且仅当对所有 $i,j,k$ 有 $\Gamma^k_{ij}=\Gamma^k_{ji}$；$\nabla$ 与 $g$ 相容当且仅当对所有 $i,j,k$ 有
$$
\partial_i g_{jk}=A_{ijk}+A_{ikj}.
\tag{8.2}
$$

**证明。** 由命题 8.2 和括号的定义，
$$
\nabla_XY-\nabla_YX-[X,Y]
=\sum_{i,j,k}X^iY^j(\Gamma^k_{ij}-\Gamma^k_{ji})\partial_k.
$$
取 $X=\partial_i$、$Y=\partial_j$，由坐标基的线性无关性得到系数的对称性。反过来，系数对称便使右边对任意 $X,Y$ 都为零。

再展开 $g(Y,Z)=\sum_{j,k}g_{jk}Y^jZ^k$。将定义 8.3 的相容等式右边移到左边，利用式（8.1），对 $Y^j,Z^k$ 求导的项分别抵消，余下
$$
\sum_{i,j,k}X^iY^jZ^k
\bigl(\partial_i g_{jk}-A_{ijk}-A_{ikj}\bigr).
$$
分别取 $X=\partial_i$、$Y=\partial_j$、$Z=\partial_k$，得到式（8.2）。反过来，式（8.2）使每个括号里的差都为零，故相容等式对任意三个场都成立。

## 8.3 从度量分量解出联络

式（8.2）给出的是两个未知量的和。要把其中一个单独解出来，可以交换三个下标，再利用无挠所给出的对称性消去多余的项。

**定理 8.5（坐标域内的存在与唯一性）。** 设 $U\subset\mathbb R^n$ 是开集，$g$ 是 $U$ 上的光滑正定度量。在 $U$ 上恰有一个无挠且与 $g$ 相容的联络。记 $(g^{ij})$ 为 $(g_{ij})$ 的逆矩阵，则这个联络的系数为
$$
\Gamma^k_{ij}=
\frac12\sum_\ell g^{k\ell}
\bigl(\partial_i g_{j\ell}+\partial_j g_{i\ell}-\partial_\ell g_{ij}\bigr).
\tag{8.3}
$$
这个联络称为 $g$ 的 Levi-Civita 联络，式（8.3）给出它在当前坐标下的 Christoffel 系数。

**证明。** 先假定联络满足两条约束。由命题 8.4，无挠给出 $A_{ijk}=A_{jik}$。相容给出
$$
\begin{aligned}
\partial_i g_{jk}&=A_{ijk}+A_{ikj},\\
\partial_j g_{ik}&=A_{jik}+A_{jki},\\
\partial_k g_{ij}&=A_{kij}+A_{kji}.
\end{aligned}
$$
前两式相加再减去第三式。由于 $A_{ikj}=A_{kij}$、$A_{jki}=A_{kji}$，右边只剩 $2A_{ijk}$，故
$$
A_{ijk}=\tfrac12\bigl(\partial_i g_{jk}+\partial_j g_{ik}-\partial_k g_{ij}\bigr).
$$
正定性保证 $(g_{ij})$ 可逆。用逆矩阵从 $A_{ij\ell}$ 解回 $\Gamma^k_{ij}$，得到式（8.3）。因此任何满足要求的联络都只能有这些系数，而命题 8.2 说明这些系数至多确定一个联络。

接着直接验证存在。用式（8.3）定义 $\Gamma^k_{ij}$。逆矩阵的元素是余子式与非零行列式之商，所以这些系数都光滑，命题 8.2 给出一个联络。式（8.3）在交换 $i,j$ 时不变，故由命题 8.4，该联络无挠。把式（8.3）代回 $A_{ijk}=\sum_\ell\Gamma^\ell_{ij}g_{\ell k}$，逆矩阵与原矩阵相乘，得到上面的 $A_{ijk}$ 公式。于是
$$
A_{ijk}+A_{ikj}
=\tfrac12(\partial_i g_{jk}+\partial_i g_{kj})
=\partial_i g_{jk},
$$
其中其余偏导项成对抵消。再用命题 8.4，所得联络确实与 $g$ 相容。

**反例 8.6（允许退化时，存在性可能失败）。** 在 $U=(-1,1)$ 上取光滑对称双线性型 $g=x^2\,dx\otimes dx$。它只在 $x=0$ 退化。若把定义 8.3 的相容等式照样用于这个 $g$，并将三个向量场都取成 $\partial_x$，就得到
$$
2x=2x^2\Gamma^1_{11}.
$$
在 $0$ 处，这条等式本身不限制系数；可是在每个 $x\ne0$ 处，它都强迫 $\Gamma^1_{11}=1/x$。这个函数在 $0$ 处没有连续延拓，因而整个 $U$ 上甚至不存在与此双线性型相容的光滑联络。只检查退化点处的等式，发现不了这个障碍。

## 8.4 极坐标中的非零系数与零曲率

一个坐标向量场沿另一个方向求导不为零，并不意味着有曲率。这里要比较的是两次求导交换顺序后的差。普通函数在交换求导顺序时已经有 $[X,Y]$ 这一差额，因此对向量场作比较时，也要扣除沿 $[X,Y]$ 的一次求导。

**定义 8.7（曲率算子）。** 对 $U$ 上的联络 $\nabla$ 和任意光滑向量场 $X,Y,Z$，定义
$$
R(X,Y)Z=\nabla_X\nabla_Y Z-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z.
$$
若对所有这样的 $X,Y,Z$，$R(X,Y)Z$ 都恒为零，就称该联络在 $U$ 上曲率为零。

**命题 8.8（用坐标基检验曲率）。** 设 $U\subset\mathbb R^n$ 是开集，$\nabla$ 是其上的联络。其曲率算子在三个输入上分别是 $C^\infty(U)$ 线性的，且 $R(Y,X)Z=-R(X,Y)Z$。因此 $R(X,Y)Z$ 在一点的值只依赖三个场在该点的值，且 $R$ 恒为零当且仅当所有 $R(\partial_i,\partial_j)\partial_k$ 恒为零。

**证明。** 实三线性和交换前两项变号由定义 8.7 及括号的公式得出。对 $f\in C^\infty(U)$，由括号的分量式和乘积法则有 $[fX,Y]=f[X,Y]-Y(f)X$。将 $X$ 换成 $fX$，按定义 8.1 展开，曲率式中的第二项额外产生 $-Y(f)\nabla_XZ$，第三项额外产生 $+Y(f)\nabla_XZ$，故 $R(fX,Y)Z=fR(X,Y)Z$。由交换前两项变号，第二项输入也具有同样的线性。

将 $Z$ 换成 $fZ$，前两次复合求导都含有 $X(f)\nabla_YZ$ 和 $Y(f)\nabla_XZ$，相减后抵消。除 $fR(X,Y)Z$ 外，只剩
$$
\bigl(X(Y(f))-Y(X(f))-[X,Y](f)\bigr)Z=0,
$$
其中用到了本章 8.2 节的括号恒等式。最后，把三个场分别按坐标基展开，得到
$$
R(X,Y)Z=\sum_{i,j,k}X^iY^jZ^k R(\partial_i,\partial_j)\partial_k.
$$
这个公式给出逐点结论和零曲率的充分条件；必要性由直接取三个坐标场得到。

**例题 8.9（平面极坐标）。** 在 $V=(0,\infty)\times(-\pi/2,\pi/2)$ 上，用 $F(r,\theta)=(r\cos\theta,r\sin\theta)$ 表示平面右半部分。求欧氏度量在此极坐标域内的 Levi-Civita 联络系数，并检验其曲率是否为零。

**解。** 在右半平面 $x>0$，逆坐标为 $r=\sqrt{x^2+y^2}$、$\theta=\arctan(y/x)$，二者都光滑。坐标向量经 $dF$ 送到平面后分别为
$$
F_r=(\cos\theta,\sin\theta),\qquad
F_\theta=(-r\sin\theta,r\cos\theta).
$$
取欧氏内积得到 $g_{rr}=1$、$g_{r\theta}=0$、$g_{\theta\theta}=r^2$，逆矩阵的对角元为 $1,r^{-2}$。度量分量中只有 $\partial_r g_{\theta\theta}=2r$ 这一项偏导不为零。由定理 8.5，所有非零系数是
$$
\Gamma^r_{\theta\theta}=-\tfrac12(2r)=-r,\qquad
\Gamma^\theta_{r\theta}=\Gamma^\theta_{\theta r}
=\tfrac12r^{-2}(2r)=\frac1r.
$$

令 $P=\partial_r$、$Q=\partial_\theta$。因此 $\nabla_PP=0$、$\nabla_PQ=\nabla_QP=r^{-1}Q$、$\nabla_QQ=-rP$。开头漏掉的正是 $\nabla_PQ$：它满足 $2g(\nabla_PQ,Q)=2r=P(g(Q,Q))$。

因为 $[P,Q]=0$，由定义 8.7 和联络的乘积法则，
$$
\begin{aligned}
R(P,Q)P&=\nabla_P(r^{-1}Q)-\nabla_Q(0)
       =-r^{-2}Q+r^{-2}Q=0,\\
R(P,Q)Q&=\nabla_P(-rP)-\nabla_Q(r^{-1}Q)
       =-P-(-P)=0.
\end{aligned}
$$
第二行用到了 $Q(r)=0$。由命题 8.8，这两项已足以检验零曲率：前两个输入相同时结果为零，反序时只变号，第三个输入只需取 $P,Q$。所以这里的联络系数确实不全为零，曲率却处处为零。至于 $r=0$，它不在这个坐标域中；在那里 $F_\theta=0$，极坐标不再给出一组基，不能从 $1/r$ 的发散推断平面原点的曲率。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1**　设 $U\subset\mathbb R$ 是非空开集，不要求连通。给定度量 $g=a(x)^2\,dx\otimes dx$，其中 $a$ 是 $U$ 上的光滑正函数。求其 Levi-Civita 联络的唯一系数，找出满足 $\nabla_{\partial_x}Y=0$ 的所有光滑场 $Y$，并计算这些场的长度平方。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2**　在 $\mathbb R^2$ 上取欧氏度量，记 $D_XY=\sum_kX(Y^k)\partial_k$。令 $J$ 逐点线性地满足 $J\partial_1=\partial_2$、$J\partial_2=-\partial_1$。对常数 $a\in\mathbb R$，令
$$
\nabla^{(a)}_XY=D_XY+aX^1JY.
$$
证明它是与欧氏度量相容的联络，并判定它何时无挠。另给出一个无挠但与欧氏度量不相容的联络。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3**　设 $\nabla,\widetilde\nabla$ 是开集 $U\subset\mathbb R^n$ 上的两个联络。证明 $A(X,Y)=\nabla_XY-\widetilde\nabla_XY$ 在两个输入上都是 $C^\infty(U)$ 线性的，并说明为什么 $A(X,Y)(p)$ 只依赖 $X(p),Y(p)$。若两个联络均无挠且都与同一个光滑正定度量 $g$ 相容，不用 Christoffel 系数公式证明 $A=0$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4**　在例题 8.9 的极坐标域中，令 $E=\partial_r$、$H=r^{-1}\partial_\theta$。验证这两个场在每一点构成正交单位基，计算 $[E,H]$ 以及 $\nabla_EE,\nabla_EH,\nabla_HE,\nabla_HH$。为什么不能把这组场当成坐标基，凭它们的内积为常数就在式（8.3）中得到零系数？

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5**　设 $I,J\subset\mathbb R$ 是非空开区间，$b:I\to(0,\infty)$ 光滑。在 $I\times J$ 上取
$$
g=dx\otimes dx+b(x)^2\,dy\otimes dy.
$$
求其 Levi-Civita 联络的全部系数，并计算 $R(\partial_x,\partial_y)\partial_x$ 与 $R(\partial_x,\partial_y)\partial_y$。确定哪些 $b$ 使曲率处处为零；若 $I=\mathbb R$，条件还能如何简化？

</div>
