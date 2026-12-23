# 第三十章　全纯离散级数：单侧权在圆盘里是什么

上一章的某些主级数在正权一侧有一个起点：从最低那格无法再下降，却能无限上升。仅有这串权还看不到酉范数，也不能说明「离散」为何有道理。圆盘中的全纯幂级数恰好只有非负次项，提供了一个不会越过起点的空间。本章把每一条权直线认成一项单项式，再把这些函数等距嵌进群自身的平方可积函数；离散级数不再只是对权图的命名。

## 30.1　先把旋转方向固定下来

记 $\mathbb D=\{z\in\mathbb C:|z|<1\}$。用 Cayley 矩阵 $C=\begin{pmatrix}1&-i\\1&i\end{pmatrix}$，把上半平面的分式线性坐标送到 $(w-i)/(w+i)\in\mathbb D$。它把上一章的实群共轭到
$$
\operatorname{SU}(1,1)=
\left\{\begin{pmatrix}\alpha&\beta\\\overline\beta&\overline\alpha\end{pmatrix}:
|\alpha|^2-|\beta|^2=1\right\}.
$$
确实，对实矩阵 $\begin{pmatrix}a&b\\c&d\end{pmatrix}$，共轭后的上行是 $\alpha=(a+d+i(b-c))/2$、$\beta=(a-d-i(b+c))/2$，下行满足共轭形式；行列式保留为 1。反向由这四个实、虚部解出 $a,b,c,d$，给出整个指定群。特别地，$k_\theta$ 对应 $\operatorname{diag}(e^{-i\theta},e^{i\theta})$。这一边的负号决定后续计算出的正权方向。

对 $h\in\operatorname{SU}(1,1)$，定义
$$
j(h,z)=\overline\beta z+\overline\alpha,\qquad
\phi_h(z)=\frac{\alpha z+\beta}{j(h,z)}.
$$
$|\alpha|>|\beta|$，因此分母在闭圆盘上也不为零。相乘矩阵给出因子关系 $j(h_1h_2,z)=j(h_1,\phi_{h_2}(z))j(h_2,z)$；并且
$$
1-|\phi_h(z)|^2=\frac{1-|z|^2}{|j(h,z)|^2},\qquad
\phi_h'(z)=j(h,z)^{-2}.
\tag{30.1}
$$
第一式来自分子与分母的模平方之差，混合项抵消；第二式用行列式为一。故每个 $\phi_h$ 是圆盘自同构，逆由 $h^{-1}$ 给出。

## 30.2　全纯空间的权、范数和梯子

取整数 $\ell\ge2$。以 $dA=dx\,dy$ 记平面面积，令 $\mathcal H_\ell$ 为圆盘中范数
$$
\|F\|_\ell^2=\frac{\ell-1}{\pi}
\int_{\mathbb D}|F(z)|^2(1-|z|^2)^{\ell-2}\,dA(z)
$$
有限的全纯函数空间。对 $h$ 定义
$$
(\Pi_\ell(h)F)(z)=j(h^{-1},z)^{-\ell}F(\phi_{h^{-1}}(z)).
\tag{30.2}
$$
整数幂不需要选择对数分支。因子关系和自同构复合保证 (30.2) 是表示；这里的逆元使表示的乘法方向与上一章一致。

若 $F(z)=\sum_{j\ge0} c_j z^j$，在固定半径上用圆周正交，再按半径积分（非负项可单调交换），得
$$
\|F\|_\ell^2=\sum_{j\ge0}|c_j|^2 v_j,\qquad
v_j=(\ell-1)\int_0^1 t^j(1-t)^{\ell-2}dt
=\frac{(\ell-1)!\,j!}{(\ell+j-1)!}.
\tag{30.3}
$$
末式由分部积分，初始 $v_0=1$。倒数 $v_j^{-1}$ 是关于 $j$ 的多项式，故有限右端的系数序列用 Cauchy–Schwarz 在任何紧子圆盘上都给一致收敛的幂级数；这将空间识别为完备的带权 $\ell^2$。单项式两两正交并张成稠密子空间。

由 (30.1)，欧氏面积的 Jacobian 在 $u=\phi_{h^{-1}}(z)$ 下是 $|j(h^{-1},z)|^{-4}$，权因子另带 $|j(h^{-1},z)|^{-2(\ell-2)}$，乘起来正是 (30.2) 的模平方因子。所以 $\Pi_\ell(h)$ 是酉的。强连续性在多项式上由闭圆盘分母一致离零及有界收敛得到，再通过酉性用稠密多项式推广。

仍用[上一章](29_real_principal_series_and_k_type_breaks.md)的 $J,H,S,N,X_\pm$，把它们经 $C$ 共轭再作用。$k_\theta^{-1}$ 对应 $\operatorname{diag}(e^{i\theta},e^{-i\theta})$，故对 $z^j$ 的作用是乘 $e^{i(\ell+2j)\theta}$。共轭后的 $\exp(tH)$ 的上行是 $(\cosh t,\sinh t)$，$\exp(tS)$ 的上行是 $(\cosh t,-i\sinh t)$。将逆元代入 (30.2) 并求导，得到
$$
HF=(z^2-1)F'+\ell zF,\qquad
SF=i\bigl((1+z^2)F'+\ell zF\bigr).
$$
例如对 $\exp(tH)$，逆变换的分母是一阶 $1-tz$，其分式是一阶 $z+t(z^2-1)$，所以两项符号一并确定。于是
$$
N z^j=(\ell+2j)z^j,\qquad
X_+ z^j=(\ell+j)z^{j+1},\qquad
X_-z^j=-j z^{j-1},
\tag{30.4}
$$
其中 $j=0$ 时末项取零。这里的求导也是范数中的求导：对每个多项式，单位元附近的分母一致远离零，差商及其极限在闭圆盘上一致受控。

**命题 30.1。** $\Pi_\ell$ 是不可约酉表示；其 $K$ 有限模同构到 $\mathcal V_{\ell-1,\epsilon}$ 的上尾，$\epsilon$ 取 $\ell$ 的奇偶。

**证明。** 若一个非零闭不变子空间含非零 $F$，用圆群的 Fourier 投影积分可分离出其中非零的某个单项式，因为闭性使积分仍在子空间内。由刚证明的范数求导，子空间在该向量的升降操作下仍封闭。用 (30.4) 下降到 $1$，再升到所有单项式，稠密性给整个空间。为辨认 $K$ 有限模，把 $z^j$ 对应到上一章的 $e_{\ell+2j}$；把 $s=\ell-1$ 代回 (29.3)，两个系数恰为 $\ell+j$ 和 $-j$。取表示的复共轭则得到负权一侧：$X_+$ 与 $X_-$ 在共轭下互换，故对应到下尾。这个结论没有宣布整个主级数在这些参数处与两份酉表示作直和。

## 30.3　一个矩阵系数给出正则表示中的闭分量

在圆盘上用 $d\nu(z)=dA(z)/(\pi(1-|z|^2)^2)$；(30.1) 表明它在圆盘作用下不变。把 $K$ 质量取一，并选 $G$ 的 Haar 归一，使 $G/K\simeq\mathbb D$ 上的商测度为 $d\nu$，对应 $hK\mapsto\phi_h(0)$。这个归一可直接构造：用上行为 $(1,z)/\sqrt{1-|z|^2}$ 的矩阵 $h_z$ 作连续截面，先在 $h_zK$ 上按 $K$ 的概率测度积分，再按 $d\nu$ 积分。左乘会变换 $z$ 并在纤维内平移 $K$，因此该积分左不变。这里把实群通过 $C$ 同圆盘群认同。

内积取在第一变量上线性。由 (30.3)，常数 $1$ 是单位向量，$\langle F,1\rangle_\ell=F(0)$。用以下矩阵系数把 $\mathcal H_\ell$ 送入群函数：
$$
\mathcal J F(h)=\langle\Pi_\ell(h^{-1})F,1\rangle_\ell
   =j(h,0)^{-\ell}F(\phi_h(0)).
\tag{30.5}
$$
它与左正则作用相容，因为 $\mathcal J(\Pi_\ell(g)F)(h)=\mathcal JF(g^{-1}h)$。若 $z=\phi_h(0)$，则 $|j(h,0)|^{-2}=1-|z|^2$；模平方只依赖 $hK$。按刚才的积分归一，
$$
\|\mathcal JF\|_{L^2(G)}^2
=\int_{\mathbb D}|F(z)|^2(1-|z|^2)^\ell\,d\nu(z)
=\frac{\|F\|_\ell^2}{\ell-1}.
\tag{30.6}
$$
所以乘 $\sqrt{\ell-1}$ 后是等距嵌入，像是左正则表示中的闭不变子空间，正交补也不变。与不可约性合起来，这就给出此处所说的全纯离散级数。取 $F=1$，其矩阵系数平方积分恰为 $1/(\ell-1)$，常数随 Haar 归一而定。$\ell=1$ 时，常数函数在由公式提示的面积权下已发散，不能靠同样的圆盘积分获得这一结论。参见 [Knapp–Trapa，讲义第 7 讲](https://www.math.utah.edu/~ptrapa/Knapp-Trapa.pdf#page=67) 的实秩一离散级数；本章不使用全体离散级数的分类。

## 习题

<div data-mb-exercise="ch30-ex01">

**练习 30.1。** 令 $a_t=\operatorname{diag}(e^t,e^{-t})$ 视作实群元素。求它对应的圆盘变换与分母因子，核对其在 $z=0$ 的值和导数。

</div>

<div data-mb-exercise="ch30-ex02">

**练习 30.2。** 先算 $\ell=3$ 时 $1,z,z^2$ 的范数平方，再对单位单项式 $u_j=z^j/\sqrt{v_j}$ 求 $X_+$ 和 $X_-$ 的系数，并核对二者的伴随符号。

</div>

<div data-mb-exercise="ch30-ex03">

**练习 30.3。** 对 $\ell=4$ 计算最低权向量 $1$ 上的 $X_-X_+$ 与 $\Omega$，比较主级数的参数 $s$；再写下复共轭表示的最高权和它的 Casimir 值。

</div>

<div data-mb-exercise="ch30-ex04">

**练习 30.4。** 将 $\mathcal J1$ 的平方积分用 $r=\tanh t$ 改成半径 $t\ge0$ 的积分，重新求其值，并说明形式上代 $\ell=1$ 时发生什么。

</div>

<div data-mb-exercise="ch30-ex05">

**练习 30.5。** 用单位单项式展开点值，再证明该圆盘 Hilbert 空间的再生核是 $(1-z\overline w)^{-\ell}$，求在 $w$ 点取值的线性泛函范数。

</div>

[查看本章完整题解](SOLUTIONS.md#第三十章)
