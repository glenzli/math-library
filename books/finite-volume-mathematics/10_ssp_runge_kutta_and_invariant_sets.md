# 第十章　怎样把单步稳定性带给高阶时间推进

前几章的界并非只要「空间算得对」便自动成立：高阶时间公式若用带负号的阶段组合，有可能让原本非负的格值变成负数。反过来，如果每个中间状态都是若干稳定 Euler 步的凸组合，就能逐层保留这些性质。本章用两个短公式展示这条原则，同时把时间阶数与允许步长分开。时间误差变小不等于 CFL 界可以任意放宽，也不意味着只有一个 Euler 步时的几何图像仍成立。

## 10.1　一次 Euler 更新知道什么

设 $\mathcal L(U)$ 为有限维自治半离散右端，写 $\mathcal E_\tau(U)=U+\tau\mathcal L(U)$。例如非均匀迎风为 $(\mathcal L(U))_j=(a/h_j)(U_{j-1}-U_j)$；前章证明了在 $\tau\le\min_jh_j/a$ 时，它保留非负性、区间约束、质量和一些稳定估计。

考虑二级与三级更新：
$$
\begin{aligned}
Y&=\mathcal E_\tau(U),&
S_2(U)&=\tfrac12U+\tfrac12\mathcal E_\tau(Y),\\
Y_1&=\mathcal E_\tau(U),&
Y_2&=\tfrac34U+\tfrac14\mathcal E_\tau(Y_1),&
S_3(U)&=\tfrac13U+\tfrac23\mathcal E_\tau(Y_2).
\end{aligned}
\tag{10.1}
$$
它们称为二阶和三阶 SSP Runge–Kutta 更新。SSP 的含义不是采用某个统一的稳定性范数，而是把 Euler 已有的强稳定性质按同一个步长继承下来。

**定理 10.1（凸性继承）。** 固定 $0\le\tau\le\tau_0$，设凸集 $K$ 被 $\mathcal E_\tau$ 映入自身。则 (10.1) 的所有状态仍在 $K$。若凸函数 $\Phi$ 在 Euler 下不增，即 $\Phi(\mathcal E_\tau(U))\le\Phi(U)$ 对 $U\in K$ 成立，则 $\Phi(S_i(U))\le\Phi(U)$，$i=2,3$。若距离来自任意范数且 Euler 对 $K$ 上所有两状态非扩张，则两个终步也在该范数下非扩张。

**证明。** 从 $U\in K$ 出发，首先用 Euler 性质，后用凸性合成阶段，依次保留 $K$。二级法中 $\Phi(Y)\le\Phi(U)$，故 $\Phi(\mathcal E_\tau(Y))\le\Phi(U)$，Jensen 处理末式；三级法同样先在 $Y_2$ 处用 Jensen，再过最后的半离散步。对两组初值，在每一级按相同系数配对：Euler 不增大两个被配对状态的距离，再用三角不等式，它们的凸组合不超过初始距离。两种方法各级都满足，故得到终步结论。证毕。

若线性泛函 $M$ 被 Euler 保持，则每级的 $M$ 相同，线性直接给出终步守恒，不需要用不等式。这个论证一般不提供对非凸不变量（例如状态必须是某个有限集合的顶点）的保护。可参看 [Gottlieb、Shu 与 Tadmor 的原论文](https://epubs.siam.org/doi/10.1137/S003614450036757X)。

## 10.2　二阶和三阶，则必须另算

令 $F=\mathcal L(U)$、$A=\mathcal L'(U)$、$B=\mathcal L''(U)$。在解及各阶段所在邻域中取 $\mathcal L$ 足够光滑，例如 $C^3$，从同一个精确初始状态起步。对自治方程微分，真实解在时间 $\tau$ 后展开为
$$
U+\tau F+\tfrac12\tau^2 AF+
\tfrac16\tau^3\big(A^2F+B[F,F]\big)+O(\tau^4).
\tag{10.2}
$$

**命题 10.2（光滑阶段的阶数）。** $S_2$ 与 (10.2) 匹配到二次，$S_3$ 匹配到三次；对应局部一步误差分别为 $O(\tau^3)$、$O(\tau^4)$。

**证明。** 对二级法，$\mathcal L(Y)=F+\tau AF+O(\tau^2)$，代回就得到前三项。对三级法，先算
$$
Y_2=U+\tfrac{\tau}{2}F+\tfrac{\tau^2}{4}AF+
\tfrac{\tau^3}{8}B[F,F]+O(\tau^4).
$$
再用
$$
\mathcal L(Y_2)=F+\tfrac{\tau}{2}AF+
\tfrac{\tau^2}{4}A^2F+\tfrac{\tau^2}{8}B[F,F]+O(\tau^3).
$$
因此 $\mathcal E_\tau(Y_2)=U+\tfrac32\tau F+\tfrac34\tau^2AF+
\tfrac14\tau^3(A^2F+B[F,F])+O(\tau^4)$，末式乘 $2/3$ 就得到 (10.2) 的系数。证毕。

若在固定时间段的阶段邻域中右端有统一 Lipschitz 常数且所需导数有界，单步映射的 Lipschitz 常数为 $1+C\tau$。将 $\|e_{n+1}\|\le(1+C\tau)\|e_n\|+C'\tau^{r+1}$ 迭代，起始误差为零时得到 $O(\tau^r)$ 的全局时间误差。这里的阶数是固定半离散系统、足够光滑时的结论；它不能直接宣布包含斜率限制器或间断解的整套时空算法处处具有同阶精度。

## 10.3　在线性迎风中，稳定范围能直接看见

均匀周期网格记 $S$ 为上游循环移位，$(SU)_j=U_{j-1}$。Euler 一步为 $(1-\nu)I+\nu S$，$\nu=a\tau/h$。二级法由 $\tfrac12I+\tfrac12((1-\nu)I+\nu S)^2$ 给出，于是
$$
S_2=(1-\nu+\nu^2/2)I+(\nu-\nu^2)S+(\nu^2/2)S^2.
\tag{10.3}
$$

**例 10.3（正性不会自动越过 Euler 界）。** 若至少有三格，$I,S,S^2$ 把单格脉冲送到三个不同的位置。对 $\nu>1$，$S$ 的系数 $\nu-\nu^2<0$，故某一新格值变负。$\nu=1$ 时 Euler 正好整体移一格，二级法反而是原数据和移两格数据各一半。两者保持同样的非负性并不意味着两者是同一个输运算子。

使用第八章重构时，应先用其前向 Euler 公式检查想保留的具体性质，然后再用这里的组合。已掌握前向 Euler 的总变差不增，不必重复做整个阶段的逐格证明；若没有两解收缩的 Euler 证明，就不能从 SSP 名称猜出这一性质。

## 习题

<div data-mb-exercise="ch10-ex01">

**10.1** 在第九章三格例 $(h_1,h_2,h_3)=(1,2,1),d=1/2,U=(0,2,4)$ 中，算出 $S_2(U)$ 的各格值与总质量。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 假设 Euler 在某个凸集里保持非负并收缩加权 $\ell^1$ 距离。用差的分解逐级写出 $S_3$ 的两解距离界。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 对三格均匀周期网格取 $\nu=3/2$，用单格脉冲确定二级法产生的负值，并核对系数之和。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 对测试方程 $\dot u=\lambda u$，记 $z=\tau\lambda$，计算 $S_2,S_3$ 的放大因子；分别找出与 $e^z$ 首个不匹配的幂次。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 在三格且 $\nu=1$ 时，证明每次 Euler 更新将单格单位脉冲送到另一个单格单位脉冲，但 $S_2$ 不保持这些脉冲构成的集合。为什么这不与定理矛盾？

</div>

[习题解答](SOLUTIONS.md#第十章)
