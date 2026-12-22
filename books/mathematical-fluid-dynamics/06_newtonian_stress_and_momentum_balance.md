# 第六章　想推动一小块流体，力是从哪里传进去的

同样一杯液体，静止时会压住杯底；拖动液面时，表层又会把下面的液体带走。前者可以只靠法向压力，后者必须有切向力。前几章从速度方程算出压强和涡量；本章反过来，从一个随流体移动的小区域出发，把表面力和体力放进动量平衡，再看看哪些材料假设产生了熟悉的黏性项。

## 6.1 一个矩阵记录各个方向的面力

在 $\mathbb R^d$（$d\ge2$）的固定欧氏坐标中，速度 $\mathbf u$、密度 $\rho>0$、应力和体力均取足以作以下求导的光滑性。记 $\nabla\mathbf u=(\partial_j u_i)_{i,j}$。**定义 6.1（Cauchy 应力与随流导数）。** 设一块微小面的单位外法向为 $\mathbf n$。取应力矩阵 $\sigma$，按
$$
\mathbf t(\mathbf n)=\sigma\mathbf n,\qquad
(\operatorname{div}\sigma)_i=\sum_{j=1}^d\partial_j\sigma_{ij}
$$
定义周围介质施给内部流体的单位面积力和应力散度。$\mathbf f$ 则是单位体积的体力，例如单位质量重力 $\mathbf g$ 对应 $\mathbf f=\rho\mathbf g$。随流导数记为 $\mathrm D_t=\partial_t+\mathbf u\cdot\nabla$。压力取压缩为正的常用约定，纯压力应力是 $-pI$，因此在 $\mathbf n$ 方向外表面施加的力为 $-p\mathbf n$，指向里侧。这里把面力对 $\mathbf n$ 的线性表示作为连续介质模型的出发点，不用它反过来证明材料的微观行为。

**命题 6.2（从随流区域到局部动量方程）。** 假设密度满足 $\partial_t\rho+\operatorname{div}(\rho\mathbf u)=0$。对每一小块随流体运动的光滑有界区域 $M(t)$，若
$$
\frac{d}{dt}\int_{M(t)}\rho\mathbf u\,dx
=\int_{M(t)}\mathbf f\,dx+\int_{\partial M(t)}\sigma\mathbf n\,dS,
\tag{6.1}
$$
则 $\rho\mathrm D_t\mathbf u=\operatorname{div}\sigma+\mathbf f$。反过来，局部方程与连续性方程一起也推出（6.1）。

**证明。** 用光滑流映射 $\Phi_t$ 将 $M(t)$ 写作固定参考区域的像，且令 $J_t$ 为其正 Jacobian 行列式。对流映射求空间导数，再用行列式求导公式，得到 $\frac{d}{dt}J_t=(\operatorname{div}\mathbf u)(t,\Phi_t)J_t$。因此对任一光滑向量场 $\mathbf h$，
$$
\frac d{dt}\int_{M(t)}\mathbf h\,dx
=\int_{M(t)}\bigl(\mathrm D_t\mathbf h+\mathbf h\,\operatorname{div}\mathbf u\bigr)\,dx.
$$
在 $\mathbf h=\rho\mathbf u$ 时代入连续性方程 $\mathrm D_t\rho+\rho\operatorname{div}\mathbf u=0$，积分中的密度导数恰抵消，留下 $\rho\mathrm D_t\mathbf u$。右端应力表面积分按行应用散度定理，化为应力散度的体积分。因此（6.1）等价于局部方程两边在每个这样的区域积分相等。在任一固定时刻可选任意紧含在域内的小球（并让该小球继续随流移动）；用小球任意性与连续性得到逐点相等。反向用同样的计算即可。

## 6.2 哪些速度变化会产生牛顿黏性应力

速度梯度中，对称部分与反对称部分扮演不同角色：
$$
D(\mathbf u)=\tfrac12(\nabla\mathbf u+(\nabla\mathbf u)^{\mathsf T}),\qquad
W(\mathbf u)=\tfrac12(\nabla\mathbf u-(\nabla\mathbf u)^{\mathsf T}).
$$
沿一方向 $\mathbf h$ 的小线段，长度平方变化的一阶项与 $\mathbf h^{\mathsf T}D(\mathbf u)\mathbf h$ 成正比，而 $\mathbf h^{\mathsf T}W(\mathbf u)\mathbf h=0$。例如刚体转动速度 $\mathbf u=A\mathbf x$（$A^{\mathsf T}=-A$）虽有非零梯度，却有 $D(\mathbf u)=0$。同一流体不应因只换一套正交坐标就改变其法向与切向的材料系数。

**命题 6.3（线性各向同性律的形式）。** 设 $S$ 从实对称矩阵空间到自身为线性映射，且对每个正交矩阵 $Q$ 有 $S(QAQ^{\mathsf T})=QS(A)Q^{\mathsf T}$。则存在唯一的实常数 $\mu,\lambda$，使
$$
S(A)=2\mu A+\lambda\operatorname{tr}(A)I .
\tag{6.2}
$$
反过来这样的映射满足给定的正交等变性。

**证明。** 对矩阵单位 $E_{11}$，任意对角符号翻转都固定它，故也固定 $S(E_{11})$。只翻某一个坐标即可使所涉的非对角元变号，所以 $S(E_{11})$ 必为对角矩阵。交换 $2$ 到 $d$ 之间的坐标并不改变 $E_{11}$，故输出对应的对角元都相同；可写为 $\alpha E_{11}+\lambda I$。交换第 $1$ 个坐标与第 $i$ 个坐标，得到 $S(E_{ii})=\alpha E_{ii}+\lambda I$。线性给出对全部对角 $A$ 的公式，实对称矩阵可正交对角化，故再用等变性推到所有 $A$，取 $2\mu=\alpha$。无迹对称矩阵与 $I$ 的测试分别确定 $\mu$ 与 $\lambda$，所以唯一。反向直接用迹在正交共轭下不变。

在这个模型中，**牛顿黏性应力**取 $\tau=S(D(\mathbf u))$，总应力取 $\sigma=-pI+\tau$。式（6.2）是各向同性且线性依赖 $D(\mathbf u)$ 的结论；选择只依赖这个局部形变率且没有记忆，是材料假设，不是动量守恒的结果。可参阅 [Chiang C. Mei 的流体力学讲义](https://web.mit.edu/2.21/www/Lec-notes/chap1_basics/1-6stress-strain.pdf) 对压力、形变率与黏性应力的区分。

**命题 6.4（剪切与体积变化分别耗散什么）。** 用 $A:B=\sum_{i,j}A_{ij}B_{ij}$、$|A|^2=A:A$，并设 $A_0=A-\frac{\operatorname{tr}A}{d}I$、$\zeta=\lambda+2\mu/d$。则
$$
S(A):A=2\mu|A_0|^2+\zeta(\operatorname{tr}A)^2 .
\tag{6.3}
$$
因此要对任意对称形变率都不产生负耗散，恰要求 $\mu\ge0$ 且 $\zeta\ge0$；并不分别要求 $\lambda\ge0$。

**证明。** $A_0:I=\operatorname{tr}A_0=0$，且 $I:I=d$，故 $|A|^2=|A_0|^2+(\operatorname{tr}A)^2/d$。用（6.2）展开即得。必要性用非零无迹矩阵与单位矩阵分别检验，充分性直接看两项之和。不可压时 $\operatorname{tr}D(\mathbf u)=0$，所以体积形变系数此时不进入方程。

## 6.3 动力黏度、运动黏度与变系数

**推论 6.5（回到不可压 Navier–Stokes 方程）。** 若 $\rho=\rho_0>0$、$\mu>0$ 都是常数，且 $\operatorname{div}\mathbf u=0$，则
$$
\rho_0\mathrm D_t\mathbf u=-\nabla p+\mu\Delta\mathbf u+\mathbf f,\qquad
\nu=\mu/\rho_0 .
\tag{6.4}
$$

**证明。** 应力散度是 $-\nabla p+2\mu\operatorname{div}D(\mathbf u)$；第 $i$ 分量中对称梯度的两项求导分别给 $\Delta u_i$ 与 $\partial_i\operatorname{div}\mathbf u$，后者为零。故得到（6.4）；除以 $\rho_0$ 后有运动黏度 $\nu$，相应的压力也变为 $p/\rho_0$，这就是第五章压力所用的按单位质量归一化的写法。若 $\mu$ 随位置变化，应保留 $\operatorname{div}(2\mu D(\mathbf u))$；将 $\mu$ 乘到 $\Delta\mathbf u$ 前面通常会遗漏 $\nabla\mu$ 的项。

**例题 6.6（一样匀速流动，不一定一样施力）。** 取二维剪切流 $\mathbf u=(sy,0)$，$s$ 为常数、$\mu$ 为常数，则 $D_{12}=D_{21}=s/2$，其他分量为零，故黏性应力的非零分量是 $\tau_{12}=\tau_{21}=\mu s$。外法向向上的水平面获得切向单位面积力 $\mu s$，法向向下的一面则相反。速度为常向量时没有形变率，黏性应力为零。两例的黏性应力散度却都为零：剪切例中的两面力没有消失，而是对任一闭合区域合力为零。下一章的壁面功率将用到这一差别。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　设 $\sigma=\begin{pmatrix}-3&2\\2&-1\end{pmatrix}$，取外法向 $\mathbf n=(3/5,4/5)$、切向单位向量 $\mathbf e=(-4/5,3/5)$。求 $\sigma\mathbf n$ 及其法、切向标量分量；若将外法向改为 $-\mathbf n$ 并保持同一切向基向量，哪些量变号？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　高为 $H$ 的静止液柱中，密度 $\rho(y)>0$ 可随高度 $y$ 变，单位体积重力为 $(0,-g\rho(y))$、$g>0$。给定顶部压强 $p(H)\ge0$，求 $p(y)$ 与底平面对流体的单位面积力，检查其方向。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　在 $d=3$ 中，对称形变率矩阵只有 $A_{12}=A_{21}=1/2$ 非零时，测得 $S(A)_{12}=2$；当 $A=I$ 时测得 $S(A)=9I$。求 $\mu,\lambda,\zeta$，以及 $A=\operatorname{diag}(2,-1,0)$ 时的 $S(A):A$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　在 $0\le y\le H$ 中取不可压稳态剪切 $\mathbf u=(w(y),0)$，压力为常数、无体力，动力黏度为 $\mu(y)=\mu_0(1+y/H)$，其中 $\mu_0,H>0$。给底、顶速度 $w(0)=0,w(H)=U$，求速度与切应力。为什么不能先写 $\mu(y) w''(y)=0$？

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　用连续性方程把 $\rho\mathrm D_t\mathbf u$ 写成保守形式 $\partial_t(\rho\mathbf u)+\operatorname{div}(\rho\mathbf u\otimes\mathbf u)$，约定 $(\mathbf u\otimes\mathbf u)_{ij}=u_i u_j$。再在没有空间周期条件的域内，取常密度、无体力、$\mathbf u=U(t)\mathbf e_1$，求一份使（6.4）成立的压力。

</div>
