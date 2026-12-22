# 第七章　平面应变的相容条件与 Airy 应力函数

平面上每一点都可以给出一个对称矩阵，声称它描述了附近材料的拉伸和剪切。但这些矩阵未必来自同一个位移场：沿不同路径把变化累积起来，可能得到不同的读数。本章先找出这个差异何时在局部消失，再说明为什么有洞的区域还要检查绕闭路一周的积分。换到应力一侧，同样的积分办法可以自动满足体内平衡，却仍需留下应变相容的一道检查。

## 7.1 从应变找回位移导数中丢掉的旋转

设 $\Omega\subset\mathbb R^2$ 是连通开集，$E\in C^2(\Omega;\operatorname{Sym}_2)$ 是候选应变。记
$$
\operatorname{inc}E
   =\partial_{22}E_{11}+\partial_{11}E_{22}-2\partial_{12}E_{12},
\tag{7.1}
$$
这里 $\partial_{ij}$ 表示对 $x_i,x_j$ 求混合二阶偏导，不是取矩阵的第 $i,j$ 项。

若 $E=e(u)$，位移梯度中没被 $E$ 记录的只剩反对称部分。定义线性旋转量 $\theta=(\partial_1u_2-\partial_2u_1)/2$，则
$$
Du=
\begin{pmatrix}
E_{11}&E_{12}-\theta\\
E_{12}+\theta&E_{22}
\end{pmatrix}.
\tag{7.2}
$$
要使第一行是 $du_1$ 的系数、第二行是 $du_2$ 的系数，分别需要交叉偏导相等。因此 $\theta$ 应满足
$$
d\theta=\kappa_E,\qquad
\kappa_E=(\partial_1 E_{12}-\partial_2 E_{11})\,dx_1
        +(\partial_1 E_{22}-\partial_2 E_{12})\,dx_2.
\tag{7.3}
$$
直接求外微分得 $d\kappa_E=(\operatorname{inc}E)\,dx_1\wedge dx_2$。换句话说，先要找回旋转，然后才能把两行分别积分成位移。

**定理 7.1（平面 Saint-Venant 相容条件）。** 若 $E=e(u)$ 对某个 $u\in C^3(\Omega;\mathbb R^2)$ 成立，则 $\operatorname{inc}E=0$。反过来，在单连通 $\Omega$ 中，$\operatorname{inc}E=0$ 足以保证存在这样的 $u$；所有 $u$ 只相差无穷小刚体位移。在一般连通区域中，若已知 $\operatorname{inc}E=0$，则存在全局位移当且仅当：
1. $\kappa_E$ 沿每条分段光滑闭路的积分为零；
2. 对（7.3）所得的一个 $\theta$，下列两个行一形式沿每条分段光滑闭路的积分也都为零：
$$
\alpha_1=E_{11}\,dx_1+(E_{12}-\theta)\,dx_2,\qquad
\alpha_2=(E_{12}+\theta)\,dx_1+E_{22}\,dx_2 .
\tag{7.4}
$$

**证明。** 若有位移，式（7.2）和交叉偏导相等给出（7.3），于是 $\operatorname{inc}E=0$，而（7.3）、（7.4）的三个闭路积分均因是恰当微分而消失。必要的微分条件对 $H^1$ 位移也在分布意义下成立，可直接将 $e(u)$ 代入（7.1）并交换弱偏导。

反过来，若闭路积分为零，对任意一形式 $\alpha$，从固定底点到任一点取分段光滑路径，定义 $\psi$ 为该路的 $\alpha$ 积分。两条路径的差给出一条闭路，故所得值与路径无关。在终点附近用短线段比较可知 $d\psi=\alpha$，且梯度具有 $\alpha$ 的系数光滑性。先对 $\kappa_E$ 作此操作得 $\theta\in C^2$。式（7.3）使（7.4）两行闭；用同一操作得 $u_i\in C^3$、$du_i=\alpha_i$，立刻有 $e(u)=E$。在单连通区域，闭的一形式自动满足零闭路积分：闭路可缩到一点，线积分沿同伦保持不变；这可在同伦参数方格上用有限个坐标小盘和局部原函数逐格消去内边。故只需（7.1）为零便能完成两次积分。

$\theta$ 若换成 $\theta+c$，两行只分别增加 $-c\,dx_2$、$c\,dx_1$，是恰当微分，所以条件 2 不依赖于旋转常数的选取。最后两个这样的位移的差具有零应变，由引理 6.1 的局部核论证，它是无穷小刚体位移。Saint-Venant 条件与 Poincaré 引理的关系可参看 [Amrouche、Ciarlet、Gratie 与 Kesavan](https://www.numdam.org/item/CRMATH_2006__342_11_887_0/) 的论文。

## 7.2 环域上的第二道积分可以失败

**例 7.2（局部有位移，全局差了一个平移）。** 在环域 $1<|x|<2$ 上，设
$$
q=\frac{(-x_2,x_1)}{|x|^2},\qquad
E_{11}=q_1,\quad E_{12}=q_2/2,\quad E_{22}=0.
$$
在每个足够小的坐标盘内取极角函数 $\varphi$，有 $d\varphi=q_1\,dx_1+q_2\,dx_2$，故这里的应变是局部位移 $(\varphi,0)$ 的对称梯度。于是处处 $\operatorname{inc}E=0$。局部旋转 $\theta=-q_2/2$ 本身在整个环域是单值的，所以（7.3）的闭路积分都为零。但代入（7.4），第一行变成 $q_1\,dx_1+q_2\,dx_2$；在逆时针绕孔一圈的圆周上，其积分是 $2\pi$。因此不存在全局单值位移。选择不同的旋转常数只会给这一行加上一个全局恰当项，不能消去这个积分。

## 7.3 用一个标量势自动满足平衡

现在换一个未知量。设 $\Sigma\in C^2(\Omega;\operatorname{Sym}_2)$，无体力时的平衡方程为 $\operatorname{div}\Sigma=0$，散度按行取。记
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

**定理 7.3（Airy 表示）。** 若 $\Omega$ 单连通，则对称应力 $\Sigma$ 满足 $\operatorname{div}\Sigma=0$，当且仅当存在 $\Phi\in C^4(\Omega)$ 使
$$
\Sigma=J^{\mathsf T}D^2\Phi\,J
=\begin{pmatrix}
\partial_{22}\Phi&-\partial_{12}\Phi\\
-\partial_{12}\Phi&\partial_{11}\Phi
\end{pmatrix}.
\tag{7.5}
$$
势函数 $\Phi$ 只相差一个仿射函数。在非单连通区域，表示至少局部成立，但不作全局承诺。

**证明。** 若（7.5）成立，按行求散度并交换偏导即可得到零。反过来，置
$$
A=J\Sigma J^{\mathsf T}
=\begin{pmatrix}\Sigma_{22}&-\Sigma_{12}\\-\Sigma_{12}&\Sigma_{11}\end{pmatrix}.
$$
第一行作为一形式的外微分系数为 $-\partial_1\Sigma_{12}-\partial_2\Sigma_{22}$，第二行为 $\partial_1\Sigma_{11}+\partial_2\Sigma_{12}$，都因平衡而为零。单连通性使这两行可分别积成 $dq_1,dq_2$。因为 $A$ 对称，$\partial_2 q_1=\partial_1 q_2$，所以 $q_1\,dx_1+q_2\,dx_2$ 也是闭的，再积一次得 $\Phi$。由 $D^2\Phi=A\in C^2$ 得 $\Phi\in C^4$。若两势产生相同应力，其差的 Hessian 为零，连通性使其差为仿射函数。在小坐标盘上可作同样的两次积分，得到不依赖全局拓扑的局部表示。

## 7.4 平衡之后，还需要双调和方程

取二维常系数各向同性材料 $\Sigma=\mathbb C E=2\mu E+\lambda\operatorname{tr}(E)I_2$，假设 $\mu>0,\ \lambda+\mu>0$。这里使用的是二维本构系数，不把三维平面应力与平面应变的系数换算混在计算里。

**命题 7.4（均匀各向同性、无体力时的相容方程）。** 对应力势（7.5），由本构反推的 $E=\mathbb C^{-1}\Sigma$ 满足
$$
\operatorname{inc}E
=\frac{\lambda+2\mu}{4\mu(\lambda+\mu)}\,\Delta^2\Phi .
\tag{7.6}
$$
因此在单连通区域中，$\Phi$ 给出的应力能由一个位移产生，当且仅当 $\Delta^2\Phi=0$。这叫作**双调和**方程，不是 $\Delta\Phi=0$；它只处理体内相容与平衡，边界牵引或边界位移仍须另行匹配。

**证明。** 对本构式取迹，有 $\operatorname{tr}\Sigma=2(\lambda+\mu)\operatorname{tr}E$，所以
$$
E=\frac1{2\mu}\left(\Sigma-\frac{\lambda}{2(\lambda+\mu)}\,\operatorname{tr}\Sigma\,I_2\right).
$$
由（7.5），$\operatorname{tr}\Sigma=\Delta\Phi$，再用（7.1）逐项计算，得到 $\operatorname{inc}\Sigma=\partial_{2222}\Phi+2\partial_{1122}\Phi+\partial_{1111}\Phi=\Delta^2\Phi$。同时 $\operatorname{inc}((\operatorname{tr}\Sigma)I_2)=\Delta(\operatorname{tr}\Sigma)=\Delta^2\Phi$。将两个等式代回去即得（7.6）。前因子严格为正，故局部相容等价于双调和，在单连通区再由定理 7.1 得到全局位移。常见的 Airy 约定及双调和推导可对照 [Wei Cai 的讲义 *Elasticity in One and Two Dimensions*](https://micro.stanford.edu/~caiwei/me340b/content/me340b-notes_v01.pdf#page=111)。

在具有光滑边界的地方，沿边界取使区域在行进方向左侧的单位切向 $t$，外法向 $n=-Jt$。由（7.5）及 $Jn=t$，还可直接读出牵引：
$$
\Sigma n=J^{\mathsf T}D^2\Phi\,t
        =J^{\mathsf T}\frac{d}{ds}\nabla\Phi ,
\tag{7.7}
$$
其中 $s$ 是沿边界的弧长。边界给的是法向上的应力读数，不只是给出 $\Phi$ 本身；式（7.7）说明需要沿边界看梯度怎样变化。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（从多项式应变恢复位移）。** 在 $\mathbb R^2$ 上令 $E_{11}=x_2^2$、$E_{22}=2x_1^2$、$E_{12}=k x_1x_2$。求 $k$ 的相容取值，再用（7.3）、（7.4）找出一个位移及其旋转量。说明还有哪些位移产生相同应变。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（环域里先失败的也可能是旋转积分）。** 在例 7.2 的环域上，令 $Jx=(-x_2,x_1)$，$\widetilde E=(Jx)(Jx)^{\mathsf T}/|x|^2$。局部写 $\varphi=\arg x$，证明 $\widetilde E=e(\varphi Jx)$、局部旋转量为 $\varphi$。求 $\kappa_{\widetilde E}$ 的绕孔积分，指出这一次定理 7.1 中哪一步已经不能完成。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（一个不是调和的可用应力势）。** 取 $\Phi=x_1^3 x_2$，求应力，核对 $\Delta\Phi$ 不是零函数但 $\Delta^2\Phi=0$。对常二维各向同性材料，把应力换回应变，并给出一个多项式位移实现它。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（两个应力都平衡，只有一个可由该材料的位移产生）。** 在二维单位圆盘取 Airy 势 $\Phi=|x|^4/4$。求应力，验证边界牵引为 $n$，再用（7.6）判定它是否相容。与边界牵引相同的常应力 $I_2$ 比较，结合第六章题解说明哪一个的互补能更低。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（零牵引与边界分量）。** 假定应力有一个定义到光滑边界的 Airy 势。在每个边界分量上，证明零牵引等价于 $\nabla\Phi$ 沿该分量为常向量。若边界连通，证明减去某个仿射函数后可同时取 $\Phi=0,\ \partial_n\Phi=0$。在环域上构造一个光滑 Airy 势，在两个边界均给零牵引，却不能用同一个仿射函数得到上述归一化（不要求该应力满足本构相容）。

</div>
