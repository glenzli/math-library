# 第二十九章　实主级数：圆周上的升降与断点

在前几章的非阿基米德局部域里，固定一个顶点或一条边便把表示压缩成一、两维。到了实处，紧子群是一个圆，最自然的读数是一串 Fourier 模式。每个模式只占一条直线，群的无穷小作用则把它推向相隔二格的两条直线。算清两条推移系数在哪些参数消失，就能看到原来的一串模式怎样断开。这也给下一章的全纯离散级数预留了确切的最低权位置。

## 29.1　从矩阵的第二行读紧模型

本章只处理实群 $G=\operatorname{SL}_2(\mathbb R)$。取旋转子群 $K$、
$$
k_\theta=
\begin{pmatrix}\cos\theta&-\sin\theta\\
\sin\theta&\cos\theta\end{pmatrix},
\qquad w_\theta=(\sin\theta,\cos\theta).
$$
$w_\theta$ 是第二行，$w_\theta k_\phi=w_{\theta+\phi}$。上三角群的元素写成 $\begin{pmatrix}a&b\\0&a^{-1}\end{pmatrix}$。用 $\epsilon\in\{0,1\}$ 区分 $-I$ 的两个作用，复参数记为 $s$，诱导函数满足
$$
F\left(\begin{pmatrix}a&b\\0&a^{-1}\end{pmatrix} g\right)
=\operatorname{sgn}(a)^\epsilon |a|^{s+1} F(g).
\tag{29.1}
$$
$|a|$ 的复次幂用实对数定义。此处的 $+1$ 是半模数归一，不是 $K$ 权。具体地，正对角元用共轭把上三角幺幂参数乘 $a^2$，其测度因子平方根是 $|a|$。

若 $g$ 的第二行为 $r w_\theta$，其中 $r>0$，则 $g k_{-\theta}$ 上三角、右下角为 $r$，所以 $F(g)=r^{-(s+1)}F(k_\theta)$。将 $F$ 限制为圆周函数 $f(\theta)$，(29.1) 等价于 $f(\theta+\pi)=(-1)^\epsilon f(\theta)$。反过来，一个这样的光滑圆周函数用第二行延拓，就满足 (29.1)：上三角左乘使第二行乘 $a^{-1}$，正负分别由范数和半圈处理。右平移在紧模型中为
$$
(\pi_s(g)f)(\theta)
=r_g(\theta)^{-(s+1)} f(\theta_g),
\qquad
w_\theta g=r_g(\theta)w_{\theta_g},
\quad r_g(\theta)>0.
\tag{29.2}
$$
这里只用角相位的模 $2\pi$ 类。先作一次行向量变换，再作一次，两个长度因子相乘、角度相复合，所以 (29.2) 给群表示。对 $k_\phi$，长度为一，作用只是平移 $\theta\mapsto\theta+\phi$。

## 29.2　把李代数作用写在 Fourier 基上

取三个实李代数元
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\quad
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
S=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
在复化中令 $N=-iJ$、$X_+=(H-iS)/2$、$X_-=(H+iS)/2$。用同样的符号写它们在表示上的微分。记 $e_n(\theta)=e^{in\theta}$，其中 $n\in\epsilon+2\mathbb Z$。受 $K$ 作用张成有限维空间的向量，称为 $K$ 有限向量；这里恰是这些 $e_n$ 的有限线性组合。确实，有限维圆群作用可平均一个内积，然后分解为一维角色；在一维角色空间里，由平移并取 $\theta=0$ 便识别出 $e_n$。

**命题 29.1（两条升降系数）。** 在 $K$ 有限向量空间 $\mathcal V_{s,\epsilon}$ 上，
$$
N e_n=n e_n,\qquad
X_+e_n=\frac{s+1+n}{2}e_{n+2},\qquad
X_-e_n=\frac{s+1-n}{2}e_{n-2}.
\tag{29.3}
$$

**证明。** 对 $g=\exp(tH)$，在 $t=0$ 求 $r_g$ 与 $\theta_g$ 的导数。行向量的导数 $(\sin\theta,-\cos\theta)$ 在径向 $w_\theta$ 和切向 $w'_\theta$ 上的投影分别是 $-\cos2\theta,\sin2\theta$。对 $g=\exp(tS)$，行向量导数是 $(\cos\theta,\sin\theta)$，两个投影分别是 $\sin2\theta,\cos2\theta$。所以
$$
Hf=(s+1)\cos(2\theta)f+\sin(2\theta)f',\qquad
Sf=-(s+1)\sin(2\theta)f+\cos(2\theta)f'.
$$
与 $e_n'=in e_n$ 合起来即得两个升降式；$J$ 是旋转的导数，给第一个式子。特别地，所得 $K$ 有限空间受 $K$ 与李代数保持。这是一个 $(\mathfrak g_\mathbb C,K)$ 模；不需要、也不能仅由这些式子把任意实群元素的作用限制为有限个 Fourier 模式。

三个算子满足 $[N,X_\pm]=\pm2X_\pm$、$[X_+,X_-]=N$；例如 $[H,S]=-2J$。定义
$$
\Omega=N^2+2N+4X_-X_+ .
\tag{29.4}
$$
代入括号可知它与三元都交换：例如与 $X_+$ 取括号，$[N^2+2N,X_+]=4NX_+$，而 $4[X_-X_+,X_+]=-4NX_+$；与 $X_-$ 的等式也可用 $\Omega=N^2-2N+4X_+X_-$ 同样推出。在 $e_n$ 上，其特征值为 $n^2+2n+(s+1+n)(s-1-n)=s^2-1$。所以同一个 Casimir 值未必分得开不同方向的子商。

## 29.3　哪里断开，哪边是子模

在任意非零的 $(\mathfrak g_\mathbb C,K)$ 子模中，对一份有限和施加 $N$ 的插值多项式可分离出所含的任一权项。只要相邻方向的系数非零，该项就会带出下一项。由 (29.3)，唯一可能的两个断点是 $n=-(s+1)$ 的上升和 $n=s+1$ 的下降。令 $\ell=s+1$。

* 若 $\ell$ 不是同奇偶的整数，即 $\ell\notin\epsilon+2\mathbb Z$，所有相邻权能双向走通，$\mathcal V_{s,\epsilon}$ 不可约。
* 若 $\ell\in\epsilon+2\mathbb Z$ 且 $\ell\ge1$，两条尾部 $n\ge\ell$ 与 $n\le-\ell$ 各自是不可约子模，因为向中间的最后一步恰被杀掉。商的权为 $-\ell+2,-\ell+4,\ldots,\ell-2$，相邻都能双向走通；若 $\ell\ge2$，它不可约、维数 $\ell-1$。不能把商拆回成一个不变补空间：补空间若存在，由 $N$ 的权投影必须包含 $e_{\ell-2}$，但它上升时以系数 $\ell-1\ne0$ 进入尾部。若 $\ell=1$，中间没有权，原模正是两尾的直和。
* 若 $\ell=-m\le0$ 是同奇偶的整数，$m\ge0$。中段 $-m,-m+2,\ldots,m$ 两端不能跃出，构成 $(m+1)$ 维不可约子模。商中留下 $n\ge m+2$ 与 $n\le-m-2$ 两个不可约直和分量。这个商也不会原样成为补空间：若补空间含 $e_{m+2}$，下降会以系数 $-m-1\ne0$ 落在中段。

例如偶支 $\epsilon=0$ 中，$s=-1$ 让 $e_0$ 成为常值子表示；而 $s=1$ 时相同的一维平凡类型在商里，两个尾部则在子模里。它们的 Casimir 值同为零，却不能把常值位于何层的差别抹去。

## 29.4　归一为什么正好酉

给圆周取概率测度 $d\theta/(2\pi)$。由 $\det(g)=1$，
$$
\det(w_\theta g,w'_\theta g)
=-1=-r_g(\theta)^2\,\frac{d\theta_g}{d\theta}.
$$
所以角变换是微分为 $r_g^{-2}$ 的保向圆周微分同胚（逆变换来自 $g^{-1}$）。当 $\operatorname{Re}s=0$，式 (29.2) 的模平方正好贡献 $r_g^{-2}$，可被换元吸收。故 $\pi_s$ 在带同一奇偶条件的 $L^2$ 上是酉表示；强连续性先在连续函数上由角度及长度的紧致一致收敛取得，再用稠密性推广。这里证明的是这条参数线上的酉性和上述有限权模结构，不是实群全部酉表示的分类。实处主级数的更多模型可对读 [Knapp–Trapa，《Representations of Semisimple Lie Groups》关于秩一主级数的讲义](https://www.math.utah.edu/~ptrapa/Knapp-Trapa.pdf)。

## 习题

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 对 $g=\begin{pmatrix}1&u\\0&1\end{pmatrix}$，在 $\theta=\pi/2$ 写出 $r_g$ 和 $\sin\theta_g,\cos\theta_g$，用它直接求 $(\pi_s(g)e_n)(\pi/2)$。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 在偶支中，确定什么时候 $e_0$ 不仅被 $K$ 固定，还被整个 $G$ 固定。对 $s=1$ 说明一维平凡类型位于哪一层。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 在奇支分别取 $s=2$ 与 $s=-2$，写出所有有限维中间分量及两条尾部的权集合，并用一个升降系数说明各自为何不能分裂。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 只用 (29.3) 检查 $[X_+,X_-]$ 与 $\Omega$ 在各 $e_n$ 上的作用。说明把 $s$ 替换成 $-s$ 后，哪些数据不变，哪些无需相同。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 固定实参数 $-1<s<1$。在偶支上构造一个正定 Hermitian 内积，使实李代数作用形式上斜伴随；在奇支若 $s\ne0$ 则证明这种 $K$ 不变的正定内积不存在。只在 $K$ 有限空间上工作，不需要证明某个新范数的群完备化。

</div>

[查看本章完整题解](SOLUTIONS.md#第二十九章)
