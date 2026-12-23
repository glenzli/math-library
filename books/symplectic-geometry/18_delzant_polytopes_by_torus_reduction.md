# 第十八章　从多面体的几条边，拼出一个光滑辛空间

在复平面里，模长平方就是圆相位旋转的动量，因而多组复坐标可以把一串非负数变成实际读数。若每个读数是到多面体一个面的有符号余量，读数变零时对应的相位就不再可见。本章用这个想法反过来造一个辛流形：先把面法向放进整数矩阵，再检查哪些相位要约掉，而最关键的一步是证明顶点处不会留下隐藏的有限稳定子。

## 18.1　面法向为什么要选整数基

记 $T^n=\mathbb R^n/(2\pi\mathbb Z^n)$。设 $\Delta\subset(\mathbb R^n)^*$ 是有内部的紧凸多面体，用各个实际的面（余维为一的面）写成
$$
\Delta=\{x:\langle x,u_j\rangle\ge\lambda_j,\quad j=1,\ldots,N\}.
\tag{18.1}
$$
各内法向 $u_j\in\mathbb Z^n$ 都是原始格向量，即不能再除以大于 $1$ 的整数而留在整数格中。假设每个顶点恰有 $n$ 个面相遇，且相应的 $n$ 个 $u_j$ 恰形成 $\mathbb Z^n$ 的一组基。这叫 **Delzant 条件**。独立只是在实向量空间里不共面；成整数基还要求相应行列式为 $\pm1$，没有格指数的余量。这一处更强的离散条件是后面自由性的来源。

定义 $\beta:\mathbb R^N\to\mathbb R^n$，令 $\beta(e_j)=u_j$。它在整数格上满射，因为可以只用某个顶点的 $n$ 个法向表示所有整数向量。它诱导满射 $\bar\beta:T^N\to T^n$。记 $K=\ker\bar\beta$、$\mathfrak k=\ker\beta$、$i:\mathfrak k\hookrightarrow\mathbb R^N$。这个核是维数 $N-n$ 的连通环面：选定某个顶点的列作矩阵 $B$，剩余列作矩阵 $C$，则核角度中的两组坐标满足 $\theta_B=-B^{-1}C\theta_C$ 模 $2\pi$；$B^{-1}$ 是整数矩阵，故任意 $\theta_C$ 有且只有一组 $\theta_B$。这里若只用实可逆矩阵，不一定能在周期角度里写出同样的单值解。

## 18.2　将每个面的一份余量交给一个复坐标

在 $\mathbb C^N$ 取标准辛形式 $\Omega=\sum_j dq_j\wedge dp_j$，$z_j=q_j+ip_j$，令 $T^N$ 带角度 $\theta_j$ 的第 $j$ 个圆作用为 $z_j\mapsto e^{-i\theta_j}z_j$。这与[第七章](07_moment_maps_and_circle_reduction.md)采用的动量正号相符，动量向量为 $I(z)=(|z_1|^2/2,\ldots,|z_N|^2/2)$。将 $\lambda=(\lambda_1,\ldots,\lambda_N)$ 当作 $(\mathbb R^N)^*$ 的坐标向量，取
$$
P=\{z:i^*I(z)=-i^*\lambda\}.
\tag{18.2}
$$
等式说明 $I(z)+\lambda$ 在 $\mathfrak k$ 上为零，因而有唯一的 $x\in(\mathbb R^n)^*$ 使 $I(z)+\lambda=\beta^*x$。逐坐标即
$$
I_j(z)=\ell_j(x),\qquad \ell_j(x)=\langle x,u_j\rangle-\lambda_j.
\tag{18.3}
$$
所有余量 $\ell_j$ 非负恰说明 $x\in\Delta$。反过来，任取 $x\in\Delta$，$z_j=\sqrt{2\ell_j(x)}$ 就给出 $P$ 上的一个点。零坐标的下标集合 $J_x$ 正是包含 $x$ 的面的法向标签。

**定理 18.1（Delzant 约化构造）。** 式（18.2）的动量值是正则值，$K$ 在 $P$ 上自由作用。商 $M_\Delta=P/K$ 为紧连通的 $2n$ 维辛流形。剩余环面 $T^N/K\simeq T^n$ 的动量映射由式（18.3）的 $x$ 给出，其像恰为 $\Delta$。

**证明。** $T^N$ 在 $z$ 处的稳定子是只在 $J_x$ 各坐标转相位的坐标子环面，记为 $T_{J_x}$。包含 $x$ 的最小面至少有一个顶点，凡在 $x$ 处取等的约束，在这个顶点也取等。因此 $\{u_j:j\in J_x\}$ 是该顶点整数基的一部分，$\bar\beta$ 限制到 $T_{J_x}$ 为单射。故 $K\cap T_{J_x}$ 平凡，$K$ 在所有 $z$ 上自由，包括角点。由自由性，$\mathfrak k$ 到生成向量场取值的线性映射单射；用非退化辛形式转置后的映射正是 $d(i^*I)$，所以它满射，正则性也成立。由[第十一章](11_nonabelian_reduction_and_polygon_spaces.md)的正则约化，商是辛流形，维数 $2N-2(N-n)=2n$。

$\Delta$ 紧使所有 $\ell_j(x)$ 有界，故 $P$ 闭且有界而紧。再用 $(x,\theta)\mapsto(\sqrt{2\ell_j(x)}e^{-i\theta_j})_j$ 从 $\Delta\times T^N$ 连续满射到 $P$，知 $P$ 与商都连通。剩余环面作用保留 $x$。对其生成元 $\xi\in\mathbb R^n$ 选任一提升 $\widetilde\xi\in\mathbb R^N$，在 $P$ 上
$$
\langle x,\xi\rangle=\langle I(z)+\lambda,\widetilde\xi\rangle.
$$
其微分不觉察常数 $\lambda$，由原动量方程与约化辛形式的定义，正是剩余生成场的辛收缩。故 $x$ 是所需动量，像由式（18.3）已确定。这是 [Delzant 原论文](https://www.numdam.org/article/BSMF_1988__116_3_315_0.pdf)的构造方向；这里只证明这些多面体可以实现，不证明一般环面作用动量像的刻画与流形分类。

## 18.3　每条面记录哪些相位已经消失

同一 $x$ 上所有点的模长相同，故在商上正好是一个剩余环面轨道。若剩余环面元素固定商点，任选一个提升到 $T^N$ 的元素，它的作用与某个 $K$ 元素在 $z$ 处相同；二者相除就在 $T_{J_x}$。反过来 $T_{J_x}$ 的像确实固定商点，所以剩余稳定子正是 $\bar\beta(T_{J_x})$。内部 $J_x$ 为空，故轨道自由；在一个面的相对内部，取等的法向线性独立，且数目恰等于该面的余维。因此轨道维数等于该面的维数，顶点给固定点，边对应圆轨道。

例如单纯形 $\{x_j\ge0,\sum_j x_j\le c\}$（$c>0$）的法向是各标准向量与 $-(1,\ldots,1)$，核是共同相位。式（18.2）退成 $\sum_{j=1}^{n+1}I_j=c$，于是得到[第七章](07_moment_maps_and_circle_reduction.md)的复射影空间。原来的圆约化只说明这个商怎么做；这里还读出了每个面上的轨道维数。下一章会沿内部轨道直接积分，以区分动量多面体的普通欧氏长度与角周期所决定的格长度。

## 习题

[查看本章题解](SOLUTIONS.md#第十八章)

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 对正文的 $n$ 维单纯形，逐类检查各顶点的法向确为整数基，写出 $\bar\beta$ 的核与动量层，并求剩余环面的固定点个数。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 对三角形 $\{x\ge0,\ y\ge0,\ 2x+y\le1\}$，找出顶点 $(1/2,0)$ 处的两个内法向。用同样的约化方程找出该点上方的 $K$ 稳定子，说明为什么在此处自由性失败却不妨碍微分秩满。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 对矩形 $[0,a]\times[0,b]$（$a,b>0$），计算四个内法向给出的核和两个动量条件。用共同相位的圆约化识别所得流形。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 在三维单纯形中取点 $(s,c-s,0)$，$0<s<c$。求零坐标对应的两个格法向，写出剩余环面的稳定子，并求该处轨道的维数。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 将整个 $\Delta$ 平移一个对偶向量 $v$。写出新的 $\lambda_j$，说明动量层与约化辛形式为何不变，但剩余环面的动量映射整体平移 $v$。

</div>
