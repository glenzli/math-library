# 第八章　算子可以看得很远，奇性为什么仍留在原处

微分算子只读当前点附近的值；频率滤波却可以让任一点的输入影响很远的输出。两者之间有一类算子，既允许滤波强度随位置变化，又保留一个类似微分算子的性质：远处的输入可以产生影响，但这个影响在近处是光滑的。本章先用频率估计回答算子改变了多少阶，再用核函数回答它在哪些位置和方向上可能留下奇性。

## 8.1 让频率乘子随位置变化

使用第四章的 Fourier 约定，写 $\langle\xi\rangle=(1+|\xi|^2)^{1/2}$。本章考虑在 $x$ 上具有共同紧支撑的光滑符号 $a(x,\xi)$，要求每对多重指标 $\alpha,\beta$ 都有常数使
$$
|\partial_x^\alpha\partial_\xi^\beta a(x,\xi)|
\le C_{\alpha,\beta}\langle\xi\rangle^{m-|\beta|}.
\tag{8.1}
$$
称它为阶数 $m$ 的符号。这是 $S^m_{1,0}$ 的一个局部版本：每在频率上求一次导数，就会改善一阶增长。对 Schwartz 函数 $u$，令
$$
Au(x)=(2\pi)^{-n}\int_{\mathbb R^n}e^{ix\cdot\xi}a(x,\xi)\widehat u(\xi)\,d\xi .
\tag{8.2}
$$
若 $a=b(x)\xi_j$，则 $A=b(x)(-i\partial_{x_j})$；若 $a=b(x)\langle\xi\rangle^{-1}$，则先作平滑一阶的频率滤波，再乘窗 $b$。同一写法容纳两种操作，但不宣称所有符号都是这两种因子的简单乘积。

对紧支撑分布 $u$，式 (8.2) 可先与测试函数 $\phi(x)$ 配对，再先积 $x$。利用 (8.1) 对 $x$ 分部积分，内积分快降到足以抵消 $\widehat u$ 的多项式增长，于是外面的 $\xi$ 积分绝对收敛。这个估计也由同一固定紧集上有限阶的 $\phi$ 导数控制，故定义了分布，并在 $a$ 的 $x$ 支撑外为零。

## 8.2 阶数决定 Sobolev 范数的变化

令 $\widehat a_x(\kappa,\xi)$ 表示只对第一个变量作 Fourier 变换。共同紧支撑和 $x$ 导数估计给出
$$
|\widehat a_x(\kappa,\xi)|\le C_N\langle\kappa\rangle^{-N}\langle\xi\rangle^m
\qquad(N\ge0).
\tag{8.3}
$$
例如应用足够多次 $1-\Delta_x$ 后，把产生的 $\langle\kappa\rangle^2$ 因子移到左边。再在 (8.2) 取 Fourier 变换，可得
$$
\widehat{Au}(\eta)=(2\pi)^{-n}\int\widehat a_x(\eta-\xi,\xi)\widehat u(\xi)\,d\xi .
\tag{8.4}
$$
式 (8.4) 对紧支撑分布的定义也成立：在配对中取 $e^{-ix\cdot\eta}$ 乘一扇等于一的窗，窗覆盖符号的 $x$ 支撑，随后使用 (8.3) 即可。

**命题 8.1（从 $H^s$ 到 $H^{s-m}$）。** 定义 $\|u\|_{H^s}=(2\pi)^{-n/2}\|\langle\xi\rangle^s\widehat u(\xi)\|_2$，并从 Schwartz 函数完备化得到 $H^s$。对任意实数 $s$，(8.2) 延拓为有界算子 $H^s\to H^{s-m}$。

**证明。** 对任意实数 $r$，
$\langle\eta\rangle^r\le C_r\langle\eta-\xi\rangle^{|r|}\langle\xi\rangle^r$。当 $r\ge0$，由 $\langle u+v\rangle\le\sqrt2\langle u\rangle\langle v\rangle$ 直接得到；当 $r<0$，先用同一不等式估计 $\langle\xi\rangle$，再取倒数。把 $r=s-m$ 代入 (8.4)，右侧绝对值乘 $\langle\eta\rangle^{s-m}$ 后，由
$$
C\int\langle\eta-\xi\rangle^{-N+|s-m|}
             \langle\xi\rangle^s|\widehat u(\xi)|\,d\xi
$$
控制。取 $N>n+|s-m|$，这是一个 $L^1$ 核与 $L^2$ 函数的卷积，由 Young 不等式得所需界，再由密度延拓。

重要的是 (8.3) 对远离对角 $\eta=\xi$ 的频率混合给了快降界。负阶符号仍可能混合频率，但每次需要混得很远时，矩阵条目已很小。

## 8.3 核的对角线与波前集

**定理 8.2（伪局部性与波前不扩大）。** 对满足 (8.1) 的符号和紧支撑分布 $u$，
$$
\operatorname{WF}(Au)\subseteq\operatorname{WF}(u).
\tag{8.5}
$$
特别地，若 $u$ 在某开集光滑，$Au$ 在该开集也光滑。这不表示 $Au$ 在 $\operatorname{supp}u$ 外为零。

**证明。** 第一步看核在 $x\ne y$ 处。先给
$$
K(x,y)=(2\pi)^{-n}\int e^{i(x-y)\cdot\xi}a(x,\xi)\,d\xi
$$
加光滑频率截断 $\rho(\xi/R)$，其中 $\rho$ 在零的邻域为一。对 $x\ne y$，算子 $(x-y)\cdot\nabla_\xi/(i|x-y|^2)$ 作用于指数返回同一指数。把它反复移到符号一边，每次下降一阶；切在 $|\xi|$ 与 $R$ 同量级处的截断导数也满足相同下降估计。对任一指定阶数的 $x,y$ 导数，先让它产生有限次频率幂，再作足够多次分部积分，便有对 $R$ 一致的可积上界。因此在离开对角线的紧集上，截断核连同该阶导数都收敛，$K$ 在那里光滑。若输入的支撑离开一个邻域，输出在较小邻域就是该光滑核与输入分布的配对：用截断核先验证，再按第四章的有限阶分布界取极限。这解释了远处的输入为何只给光滑项。

第二步在 $(x_0,\eta_0)\notin\operatorname{WF}(u)$ 处，选 $\chi=1$ 于 $x_0$ 的邻域且使 $\widehat{\chi u}$ 在含 $\eta_0$ 的开锥 $\Gamma$ 内快降。第一步说明 $(1-\chi)u$ 的输出在 $x_0$ 附近光滑；只看 $A(\chi u)$。在 (8.4) 中分 $\xi\in\Gamma$ 及其补集。锥内同时使用 (8.3) 与 $\widehat{\chi u}$ 的任意次下降；按 $\langle\eta\rangle^k\le C_k\langle\eta-\xi\rangle^k\langle\xi\rangle^k$ 分配权重，对每个 $k$ 都得到 $O(\langle\eta\rangle^{-k})$。锥外令 $\eta$ 属于方向闭包留在 $\Gamma$ 的较小锥；方向间隔给出 $|\eta-\xi|\ge c(|\eta|+|\xi|)$。于是 (8.3) 的任意阶衰减既能产生所需的 $\langle\eta\rangle^{-k}$，又能抵消 $\widehat{\chi u}$ 的多项式增长，并给出可积的 $\xi$ 尾部。合起来，输出在较小锥内快降，最后可由推论 5.2 加一个支撑在 $x_0$ 附近的窗。这就证明 (8.5)。

本章证明了固定阶、局部符号的映射和包含，没有构造可逆的符号，也没有从 $\operatorname{WF}(Au)$ 反推所有 $\operatorname{WF}(u)$。更完整的符号演算可参照 [Melrose 的课程讲义](https://math.mit.edu/~rbm/18.157-F09/18-157-F09.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在一维取 $a(x,\xi)=\chi(x)(1+\xi^2)^{-1/2}$，其中 $\chi$ 光滑紧支撑。验证 (8.1) 对 $m=-1$ 成立，给出对 $L^2$ 数据的输出范数。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取 $a(x,\xi)=\chi(x)(1+\xi^2)$、$u=\delta_b$。当 $b$ 不在 $\chi$ 的支撑中时和当 $\chi=1$ 于 $b$ 的邻域时，分别求输出并判定波前。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 令 $a(x,\xi)=\chi(x)\xi$，取光滑乘子 $b$。计算交换子 $[A,b]u=A(bu)-bAu$，解释它为何由一阶降到零阶。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 取 $a(x,\xi)=\chi(x)/(1+\xi^2)$ 和 $u=\delta_b$，其中 $\chi=1$ 于 $b$ 的邻域。直接求输出，确认它不必支撑在 $\{b\}$，但奇性没有增添新基点。提示：可用 $e^{-|x|}/2$ 的 Fourier 变换。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 取 $a(x,\xi)=\chi(x)e^{-|\xi|^2}$。用紧支撑分布的 Fourier 多项式增长界证明 $Au$ 光滑紧支撑；并指出这个结论为什么不只是从 (8.5) 读出来的。

</div>
