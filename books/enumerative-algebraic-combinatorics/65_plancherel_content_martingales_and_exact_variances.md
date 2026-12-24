# 第六十五章　Plancherel 增长中的内容鞅：全图内容和及平方和的精确波动

杨图逐格增长时，新增格的内容可能为正也可能为负，而且条件分布会随当前形状而改变。上一章却证明，无论当前形状怎样，新增内容的条件均值恒为零，条件二阶矩只等于当前格数。这意味着全图的内容和不是一个需要重新枚举形状的随机统计量，而是一个非常自然的鞅；内容平方和减去一个确定的二次项后同样成为鞅。利用三、四阶条件矩还能精确计算两个鞅的方差及交叉协方差，从而不用中心极限定理，也能获得清楚的尺度信息：平方内容和的主项是确定的二次量，而一般内容和的增长量级更低。

## 65.1 增长过程与两个鞅

从空图开始按 Plancherel 上升规则增长，记时刻 $n$ 的形状为 $\lambda^{(n)}$，其边缘分布为[第62章](62_plancherel_growth_down_up_chain_and_exact_spectrum.md)的 $\pi_n$。令 $\mathcal F_n$ 由时刻零至 $n$ 的全部形状决定，记 $X_{n+1}$ 为下一格的内容。定义
$$
 C_n=\sum_{(i,j)\in\lambda^{(n)}}(j-i),\qquad
 Q_n=\sum_{(i,j)\in\lambda^{(n)}}(j-i)^2.
$$
它们的初值都为零，并满足逐步增量
$$
 C_{n+1}-C_n=X_{n+1},\qquad
 Q_{n+1}-Q_n=X_{n+1}^2.
$$
由上一章[内容转移测度的条件矩](64_young_content_transition_measure_and_corner_cauchy_transform.md)，条件化于 $\mathcal F_n$（未来增长只依赖当前形状），有
$$
 \mathbb E[X_{n+1}\mid\mathcal F_n]=0,\qquad
 \mathbb E[X_{n+1}^2\mid\mathcal F_n]=n .
$$
因此 $(C_n)$ 本身是平方可积鞅，且
$$
 M_n=Q_n-\frac{n(n-1)}2
$$
也是平方可积鞅，因为
$$
 M_{n+1}-M_n=X_{n+1}^2-n.
$$
平方可积性在每个有限时刻自然成立，因为格内容绝对值至多为格数。

鞅均值随时间不变，故
$$
 \mathbb E C_n=0,\qquad
 \mathbb E Q_n=\frac{n(n-1)}2.
$$

## 65.2 通过正交鞅差计算精确方差

若 $i<j$，鞅差 $\xi_i$ 对 $\mathcal F_{j-1}$ 可测，而 $\mathbb E[\xi_j\mid\mathcal F_{j-1}]=0$，所以
$$
 \mathbb E[\xi_i\xi_j]=
 \mathbb E[\xi_i\mathbb E(\xi_j\mid\mathcal F_{j-1})]=0.
$$
两个不同鞅的不同时间鞅差也满足同样的正交性。因此鞅从零开始的方差等于各步鞅差方差之和，协方差则等于同一时刻的鞅差协方差之和。

对 $C_n$，鞅差为 $X_{k+1}$，其条件二阶矩为 $k$，故
$$
 \operatorname{Var}(C_n)
 =\sum_{k=0}^{n-1}k=\frac{n(n-1)}2.
$$
对 $M_n$，鞅差为 $X_{k+1}^2-k$，其条件平方期望为
$$
 \mathbb E[(X_{k+1}^2-k)^2\mid\mathcal F_k]
 =\mathbb E[X_{k+1}^4\mid\mathcal F_k]-k^2
 =3Q_k-\frac{k(k-1)}2.
$$
最后一等式使用条件四阶矩 $3Q_k+k(k+1)/2$。再取总体期望，利用 $\mathbb E Q_k=k(k-1)/2$ 得
$$
 \mathbb E[(X_{k+1}^2-k)^2]=k(k-1).
$$
因而
$$
 \boxed{\displaystyle
 \operatorname{Var}(Q_n)
 =\operatorname{Var}(M_n)
 =\sum_{k=0}^{n-1}k(k-1)
 =\frac{n(n-1)(n-2)}3.}
$$
这里 $Q_n$ 与 $M_n$ 相差确定常数，二者方差相同。

还可计算两种统计量的协方差。对同一时刻的鞅差，条件乘积期望为
$$
 \mathbb E[X_{k+1}(X_{k+1}^2-k)\mid\mathcal F_k]
 =\mathbb E[X_{k+1}^3\mid\mathcal F_k]=2C_k .
$$
取总体期望，由 $\mathbb E C_k=0$ 得零。不同时间的项已正交，所以
$$
 \operatorname{Cov}(C_n,Q_n)=0.
$$
这不意味着两种统计量独立；例如它们都来自同一随机杨图。这里得到的是精确的不相关性。

## 65.3 由精确矩得到尺度与弱集中

方差公式无需附加极限假设。它们直接说明，当 $n\to\infty$，
$$
 \mathbb E\left[\left(\frac{C_n}{n^2}\right)^2\right]
   =\frac{n(n-1)}{2n^4}\longrightarrow0.
$$
故 $C_n/n^2\to0$ 在平方均值中成立。实际上 $C_n$ 的标准差为 $\sqrt{n(n-1)/2}$，所以其本身的均方波动尺度为 $n$，而不是 $n^2$。

对平方内容和，利用精确均值和方差，
$$
 \mathbb E\left[\left(\frac{Q_n}{n^2}-\frac12\right)^2\right]
 =\frac{n(n-1)(n-2)}{3n^4}
   +\left(\frac{n-1}{2n}-\frac12\right)^2
 \longrightarrow0.
$$
因此 $Q_n/n^2$ 在平方均值中趋于 $1/2$。其中心化波动尺度为 $n^{3/2}$，相对于均值的 $n^2$ 尺度较小。由 Markov 不等式（对平方误差应用）同时得到在概率中的收敛。例如任意 $\varepsilon>0$、$n\ge2$，
$$
 \Pr\left(\left|Q_n-\frac{n(n-1)}2\right|
                              \ge\varepsilon n^2\right)
 \le\frac{n(n-1)(n-2)}{3\varepsilon^2n^4}.
$$
这些结论描述了有限 $n$ 的精确波动及一个弱集中极限，并未把均方收敛误说成更强的已知分布收敛或中心极限定理。若要研究归一化的 $C_n/n$ 或 $M_n/n^{3/2}$ 的极限分布，仍需额外验证更高阶的大偏差或鞅极限条件。

## 习题

<div data-mb-exercise="ch65-ex01">

写出从时刻 $n$ 到 $n+1$ 两个鞅 $C_n,M_n$ 的差，并证明其条件均值为零。

</div>

<div data-mb-exercise="ch65-ex02">

计算 $n=3$ 时三个形状 $(3),(2,1),(1,1,1)$ 的 $C_3,Q_3$，以 Plancherel 权重直接算其均值、方差与协方差，核对本章公式。

</div>

<div data-mb-exercise="ch65-ex03">

证明两个不同鞅的不同时间鞅差也正交，再计算 $C_n$ 与 $Q_n$ 的协方差为何等于零。

</div>

<div data-mb-exercise="ch65-ex04">

从条件四阶矩 $3Q_k+k(k+1)/2$ 推导 $\operatorname{Var}(Q_n)=n(n-1)(n-2)/3$。要求明确写出条件平方期望与总体期望的区别。

</div>

<div data-mb-exercise="ch65-ex05">

对 $n\ge1$，证明 $Q_n/n^2-1/2$ 的平方期望不超过 $1/(3n)+1/(4n^2)$，再给出其绝对偏差大于 $\varepsilon$ 的概率上界。

</div>
