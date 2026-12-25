# 第六十一章　单位球里的极限解为什么能在一点发散

上一章看到，若最小解支一直有界，端点仍是一个经典解，只是第一特征值降到零。若没有这个有界性，会怎样？在高维单位球上，指数 Dirichlet 方程有一个能直接写出的奇异候选，原点按对数发散，却仍属于有限能量空间。它能否真成为最小支的端点，不由写出候选这一件事决定，而取决于线性化的负势能是否被梯度能量压住；正好有一条锐的 Hardy 不等式把临界维数读出来。

## 61.1　候选有奇性，但没有藏一个点源

在单位球 $B_1\subset\mathbb R^d$，取 $d\ge3$，写 $r=|x|$、$u_s(r)=-2\log r$。由径向 Laplacian，
$$
       -\Delta u_s=2(d-2)r^{-2}=\lambda_s e^{u_s},
       \qquad \lambda_s=2(d-2).
\tag{61.1}
$$
上式先在 $r>0$ 成立。将积分域挖去半径 $\varepsilon$ 的小球，对紧支测试函数分部积分，额外的通量至多为常数乘 $\varepsilon^{d-2}$，趋零；因此分布方程没有另一个原点点源。$u_s$ 的梯度大小为 $2/r$，平方径向积分在零附近如 $\int_0^1r^{d-3}dr$，所以 $u_s\in H_0^1(B_1)$；它在球面上的值为零。

## 61.2　Hardy 界给出稳定的临界维数

**引理 61.1（本例所需的锐 Hardy 界）。** 对 $d\ge3$，
$$
       \int_{B_1}|\nabla\phi|^2
       \ge \frac{(d-2)^2}{4}\int_{B_1}\frac{\phi^2}{r^2}
       \qquad (\phi\in H_0^1(B_1)),
\tag{61.2}
$$
而常数不能增大。

**证明。** 先令 $\phi$ 光滑、紧支且避开原点，记 $h=(d-2)/2$。展开 $0\le\int|\nabla\phi+h(x/r^2)\phi|^2$。交叉项分部积分，用 $\nabla\cdot(x/r^2)=(d-2)/r^2$，得到 $\int|\nabla\phi|^2-h^2\int r^{-2}\phi^2$，所以不等式成立。此类函数在 $H_0^1(B_1)$ 中稠密：先近似为紧支光滑函数，再在半径 $\varepsilon$ 的小球附近乘平滑截断，额外梯度平方积分为 $O(\varepsilon^{d-2})$；因此 (61.2) 延拓到整个空间。

检验常数，取 $\phi(r)=r^{-h}\psi(-\log r)$，其中 $\psi$ 支持在正半轴有限区间。换元 $t=-\log r$ 后，梯度能与 $r^{-2}$ 加权平方项的比值成为
$$
            h^2+\frac{\int|\psi'(t)|^2\,dt}{\int|\psi(t)|^2\,dt}.
$$
这是因为交叉项 $\int\psi\psi'$ 为零。取 $\psi$ 在长度 $L$ 的内区间上为半个正弦波、区间外为零，第二项为 $\pi^2/L^2$。令 $L\to\infty$，说明常数锐。$\square$

奇异解的线性化二次型为 $\int|\nabla\phi|^2-\lambda_s\int r^{-2}\phi^2$。由锐 Hardy 界，它半正定当且仅当 $(d-2)^2/4\ge2(d-2)$，即 $d\ge10$。较低维数不满足，所以不能仅凭同一个显式奇异候选就断言它是最小支的极限。

## 61.3　稳定的奇异解，不能在有序方向上再有另一个解

**定理 61.2（高维单位球的极端参数与奇异极限）。** 在 $d\ge10$ 的单位球中，指数 Dirichlet 问题的极端参数是 $\lambda_*=\lambda_s$，且当 $\lambda\uparrow\lambda_s$ 时最小解逐点几乎处处趋于 $u_s$。在 $\lambda_s$ 处不存在经典解。

**证明。** 先为 $\lambda<\lambda_s$ 构造平滑上解
$$
                 w_\varepsilon(r)=\log\frac{1+\varepsilon}{r^2+\varepsilon}.
$$
它非负、边界为零且 $w_\varepsilon\le u_s$。直接求导有
$$
 \frac{-\Delta w_\varepsilon}{e^{w_\varepsilon}}
      =\frac{2}{1+\varepsilon}
           \left(d-2+\frac{2\varepsilon}{r^2+\varepsilon}\right)
      \ge\frac{\lambda_s}{1+\varepsilon}.
$$
选足够小的 $\varepsilon$，使最后一项超过 $\lambda$，便得到最小解且 $u_\lambda\le u_s$。因此 $\lambda_*\ge\lambda_s$。

再证一个有序唯一性结论：若 $v$ 是同参数 $\lambda_s$ 的有限能量弱解且 $0\le v\le u_s$，令 $w=u_s-v\ge0$。由 Hardy 及 $\int r^{-2}<\infty$，$e^{u_s}=r^{-2}$ 定义 $H_0^1$ 上的连续线性泛函；例如用 $\int r^{-2}|w|\le(\int r^{-2}w^2)^{1/2}(\int r^{-2})^{1/2}$。因此可用 $w$ 作差方程的测试函数，得到
$$
 \int|\nabla w|^2
   =\lambda_s\int e^{u_s}(1-e^{-w})w
   \le\lambda_s\int r^{-2}w^2
   \le\int|\nabla w|^2 .
$$
若 $w$ 在正测集上非零，中间第一个不等式严格，因为 $1-e^{-w}<w$ 对 $w>0$ 成立。故只能 $w=0$，即 $v=u_s$。

如果 $\lambda_s$ 有经典解，以它作上解、从零出发迭代，可得在该经典解之下的最小经典解；同一迭代也始终不超过弱上解 $u_s$，因为右端有序，并可用零边界的弱比较原理逐步验证。这给出了一个与 $u_s$ 有序的有界解，与上面的唯一性结论矛盾。更高参数的经典解会为 $\lambda_s$ 提供一个有界上解，同样不可能，故 $\lambda_*=\lambda_s$。

最后，$u_\lambda\le u_s$ 还给 $\int|\nabla u_\lambda|^2=\lambda\int e^{u_\lambda}u_\lambda\le\lambda_s\int r^{-2}u_s<\infty$ 的统一界。取单调极限，由弱紧性及被 $u_s$ 控制的 $L^2$ 收敛可认作一个 $H_0^1$ 函数。对光滑测试函数，用 $r^{-2}$ 作支配即可把方程传到 $\lambda_s$。该极限仍 $\le u_s$，应用有序唯一性，即得结论。$\square$

这说明“最低能量不为负”和“端点解正则”是两件事。在临界维数十，不等式仍足够选出奇异端点，但不提供相对于梯度能量的严格余量。

## 习题

<div data-mb-exercise="ch61-ex01">

**61.1　原点通量为何不留下质量。** 在 $r>0$ 推导 $-\Delta(-2\log r)$，计算球面 $r=\varepsilon$ 上法向通量的绝对量阶，说明为何分布方程没有 Dirac 质量。

</div>

<div data-mb-exercise="ch61-ex02">

**61.2　核对平滑上解。** 证明 $0\le w_\varepsilon\le u_s$，直接计算 $(-\Delta w_\varepsilon)/e^{w_\varepsilon}$，并为任意 $\lambda<\lambda_s$ 选一个够小的 $\varepsilon$。

</div>

<div data-mb-exercise="ch61-ex03">

**61.3　维数九的显式负方向。** 用引理的长区间半正弦测试，在 $d=9$ 找一个 $L$ 使该测试函数的奇异解线性化二次型为负。

</div>

<div data-mb-exercise="ch61-ex04">

**61.4　算出奇异解的梯度能量。** 若 $\omega_{d-1}$ 是单位球面的面积，求 $\int_{B_1}|\nabla u_s|^2$。再由径向积分核对它等于 $\lambda_s\int_{B_1}e^{u_s}u_s$。

</div>

<div data-mb-exercise="ch61-ex05">

**61.5　维数十有稳定性，却没有梯度能量的严格比例余量。** 证明 $d=10$ 时不存在 $c>0$ 使 $\int|\nabla\phi|^2-\lambda_s\int r^{-2}\phi^2\ge c\int|\nabla\phi|^2$ 对所有测试函数成立。

</div>

[查看本章题解](SOLUTIONS.md#第六十一章)
