# 第四十七章　在平坦复环面上绕一圈，为什么特殊 Lagrange 图只允许仿射截面

在欧氏二维空间中，零相位的调和势可以有许多非平凡整域解。不过当把底空间换成平坦环面并要求梯度变动具有周期性时，紧致性会带来另一种刚性，而且适用于所有维数。本章考虑复环面上的 Lagrange 截面：先将其分解为记录绕行整数次数的线性部分、平移和周期梯度，再用相位的严格椭圆性证明固定相位迫使周期势为常数。利用校准与复体积形式还能得到完全明确的面积差及二阶变分公式。

## 47.1 环面截面的整数斜率和周期势

设 $n\ge1$，考虑标准平坦复环面

$$
T_{\mathbb C}^n=\mathbb C^n/(\mathbb Z^n+i\mathbb Z^n)
=T^n_x\times T^n_y,\qquad T^n=\mathbb R^n/\mathbb Z^n .
$$

辛形式 $\omega=\sum_i dx_i\wedge dy_i$、复体积形式 $\Psi=\bigwedge_i(dx_i+i\,dy_i)$ 与 Euclidean 度量都具有平移不变性，故下降为该环面上的全局形式和度量。考虑光滑截面，即由光滑映射 $f:T^n_x\to T^n_y$ 所决定的图 $L_f=\{(x,f(x))\}$，取底空间标准定向。

映射在普遍覆盖上提升为光滑 $\widetilde f:\mathbb R^n\to\mathbb R^n$。由于 $\widetilde f(x+k)-\widetilde f(x)\in\mathbb Z^n$ 且关于 $x$ 连续，它对任一固定 $k\in\mathbb Z^n$ 为常向量；对 $k$ 的关系由差分相加为群同态，故存在整数矩阵 $A$ 使

$$
\widetilde f(x+k)=\widetilde f(x)+Ak,\qquad
\widetilde f(x)=Ax+b(x),
\tag{47.1}
$$

其中 $b$ 为光滑周期向量场。改变提升只给 $b$ 加整数常向量，不改变 $A$。图为 Lagrange 恰当 $D\widetilde f$ 为对称矩阵，因为拉回辛形式的每个 $dx_i\wedge dx_j$ 系数是两个交叉偏导的差。将 $D\widetilde f=A+Db$ 在基本胞 $[0,1]^n$ 上积分，周期偏导积分为零，所以 $A$ 本身必为对称矩阵。由此 $Db$ 也对称，周期一形式 $b(x)\cdot dx$ 为闭形式。

**引理 47.1（周期势分解）。** 任一 Lagrange 截面的提升都可写成

$$
\widetilde f(x)=Ax+c+\nabla u(x),
\tag{47.2}
$$

其中 $A$ 为整数对称矩阵，$c\in\mathbb R^n$ 为常向量而 $u$ 为光滑周期实函数。$u$ 加常数不改变截面，$c$ 在改变提升时只差整数向量。

**证明。** 由前面已知 $b\cdot dx$ 为闭形式。令 $c_i=\int_0^1 b_i(x+te_i)\,dt$，该积分不依赖起点：对任意 $j$，求偏导后用 $\partial_j b_i=\partial_i b_j$，积分得到 $b_j(x+e_i)-b_j(x)=0$。所以闭周期一形式 $(b-c)\cdot dx$ 各坐标基本圈积分都为零。提升到 $\mathbb R^n$ 后它是闭一形式，因单连通存在全局势 $u$；对每个 $i$，$u(x+e_i)-u(x)$ 等于该基本圈积分零，故 $u$ 为周期函数。其余自由度显然如上。$\square$

每个 $A$ 的斜率类中都有平坦仿射 Lagrange 截面 $f(x)=Ax+c\bmod\mathbb Z^n$。下一节说明这些也是该类中全部特殊 Lagrange 截面。

## 47.2 常相位迫使周期势消失

记 $H(x)=A+D^2u(x)$，则由第 45 章的梯度图公式，相位实提升为 $\Theta(H)=\sum_i\arctan\lambda_i(H)$。注意尽管原截面未必来自单值的环面势，提升后 $H$ 是全局周期对称矩阵，所以相位仍有这一全局实提升。若截面为特殊 Lagrange，$e^{i\Theta(H(x))}$ 恒定，由连通性，其实相位 $\Theta(H(x))=\theta_0$ 也为常数。

**定理 47.2（平坦复环面上的截面刚性）。** 任一光滑特殊 Lagrange 截面都是仿射截面 $f(x)=Ax+c\bmod\mathbb Z^n$，其中 $A$ 为整数对称矩阵；其相位为 $\Theta(A)$ 模 $2\pi$。两截面的绕行矩阵相同，且它们相差一个具有零周期的闭一形式，即相差 $\nabla u$ 而平移部分相同，则其特殊 Lagrange 代表唯一。

**证明。** 第 45 章的线性化给

$$
D\Theta(M)[B]=\operatorname{tr}((I+M^2)^{-1}B).
$$

因此 $\Theta$ 对 Loewner 次序单调：若 $B\ge0$，沿 $M+tB$ 的导数非负，因为两个半正定矩阵乘积的迹非负。当周期势达到最大值的位置，$D^2u\le0$，故 $\theta_0\le\Theta(A)$；在最小值处相反，故 $\theta_0\ge\Theta(A)$。得到 $\theta_0=\Theta(A)$ 作为实相位值，而非仅模 $2\pi$ 的相等。

再沿 Hessian 线段积分导数，有

$$
0=\Theta(A+D^2u)-\Theta(A)
=\operatorname{tr}(M(x)D^2u),
\quad
M(x)=\int_0^1(I+(A+tD^2u(x))^2)^{-1}\,dt.
\tag{47.3}
$$

周期光滑性使 $A+tD^2u$ 在全部 $x,t$ 有统一范数上界，所以 $M$ 连续且一致正定。由局部坐标中的强最大值原理，连通环面上在某点达到全局最大值的解 $u$ 必为常数。反之仿射截面的 Hessian 恒为 $A$，显然相位恒定。平移部分固定的情形中，周期势只能贡献零梯度，给所述唯一性。$\square$

因此对于同一绕行矩阵 $A$ 的截面，存在一个由 $c\in T^n_y$ 参数化的仿射特殊 Lagrange 家族；不能把它们都说成同一个截面。这里的结论针对投影到 $T^n_x$ 为一一截面的子流形，不声称所有紧特殊 Lagrange 子流形都属于这类拓扑。

## 47.3 复体积积分与准确面积差

对任意 $A,c$ 固定以及周期势 $u$，考虑截面族

$$
F_t(x)=(x,Ax+c+t\nabla u(x))\pmod{\mathbb Z^n\times\mathbb Z^n},
\qquad 0\le t\le1 .
$$

这是环面中的光滑同伦。由于 $\Psi$ 闭，Stokes 定理应用于 $[0,1]\times T^n$ 上的拉回形式得到各截面的复体积积分相等；初始为常系数，底环面体积一。由图公式

$$
\int_{T^n}\det(I+i(A+D^2u(x)))\,dx=\det(I+iA).
\tag{47.4}
$$

记 $v(H)=\sqrt{\det(I+H^2)}$、$v_A=v(A)$、$\theta_A=\Theta(A)$。取 (47.4) 乘 $e^{-i\theta_A}$ 的实部，有

$$
\int_{T^n} v(H)\cos(\Theta(H)-\theta_A)\,dx=v_A.
$$

故面积差等式为

$$
\boxed{
\operatorname{Vol}(L_f)-v_A
=\int_{T^n}v(H)\bigl(1-\cos(\Theta(H)-\theta_A)\bigr)\,dx .}
\tag{47.5}
$$

右端非负，准确刻画这个同伦类中的图相位偏差，不需对 Hessian 大小作小量近似。若等号成立，由连续性和 $v(H)>0$，有 $\Theta(H)-\theta_A$ 处处为 $2\pi$ 的整数倍，遂是特殊 Lagrange 截面，由定理 47.2 知 $u$ 常值。反过来常值势当然达到等号。虽然 (47.5) 只对 Lagrange 截面写出具体密度公式，仿射截面的校准面积下界仍对环面中同调类的所有定向紧比较子流形成立，因为闭校准 $\operatorname{Re}(e^{-i\theta_A}\Psi)$ 的积分只依赖同调类。

## 47.4 面积差的二次项与 Fourier 模态

在固定 $A,c$ 的截面类中，用 $t u$ 作为变动势，记 $V(t)=\operatorname{Vol}(F_t(T^n))$。令 $G=I+A^2$，它既是仿射图上的常系数度量矩阵，也是 (47.3) 在仿射解处的逆椭圆系数。对固定 $u$，有一致的 Taylor 展开

$$
\Theta(A+tD^2u)-\theta_A
=t\,\operatorname{tr}(G^{-1}D^2u)+O(t^2),
\qquad
v(A+tD^2u)=v_A+O(t).
$$

由于环面紧且所用矩阵函数光滑，这些余项可在 $x$ 上统一控制。代入 (47.5)，使用 $1-\cos z=z^2/2+O(z^4)$，得到

$$
V'(0)=0,\qquad
\boxed{V''(0)=v_A\int_{T^n}(\Delta_Gu)^2\,dx},
\quad
\Delta_Gu=\operatorname{tr}(G^{-1}D^2u).
\tag{47.6}
$$

这里 Laplace 算子采用 $\sum_i\partial_i^2$ 的符号约定，体积密度已经由 $v_A$ 单独提出。其核恰是常值周期势；这对应零位移而非一个额外非平凡变形。

写实光滑周期势的 Fourier 系数为 $\widehat u(k)$，$k\in\mathbb Z^n$，基函数为 $e^{2\pi i k\cdot x}$。由常系数微分及 Parseval 等式，

$$
V''(0)=16\pi^4v_A
\sum_{k\in\mathbb Z^n}(k^{\mathsf T}G^{-1}k)^2|\widehat u(k)|^2.
\tag{47.7}
$$

取 $\mu=\lambda_{\min}(G^{-1})>0$，则对非零整数向量 $k$，$k^{\mathsf T}G^{-1}k\ge\mu|k|^2\ge\mu$。故

$$
V''(0)\ge16\pi^4 v_A\mu^2\|u-\textstyle\int_{T^n}u\|_{L^2}^2,
\tag{47.8}
$$

也有更强的四阶 Fourier 权重估计。这里严格正的二阶变分是在固定绕行及平移的周期势方向上而言；若允许改变平移 $c$，面积保持不变，从而这些向量移位方向形成真实的零变形族。二者须区分，否则会把势函数的规范常数误当成整个特殊 Lagrange 模空间的全部方向。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 设 $n=2$、$A=\operatorname{diag}(1,-1)$，求对应仿射截面的相位、度量与面积。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 证明平坦复环面上不存在绕行矩阵为 $\begin{pmatrix}0&1\\0&0\end{pmatrix}$ 的光滑 Lagrange 截面。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 对 $A=0$，利用 (47.4) 证明任意二维光滑周期势 $u$ 满足 $\int_{T^2}\det D^2u=0$，再由分部积分独立验证。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 在 $n=2$、$A=\operatorname{diag}(2,0)$ 下取 $u(x)=\cos(2\pi x_1)$，计算变动图体积的二阶导数。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 对固定整数对称矩阵 $A$，证明面积极小的仿射截面随平移 $c$ 构成一个 $n$ 维实环面族；解释为何不与 (47.6) 的核仅包含常值势矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
