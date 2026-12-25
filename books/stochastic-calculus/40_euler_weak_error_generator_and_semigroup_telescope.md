# 第四十章　单条模拟轨迹有误差，为什么平均读数可能更准

前面的强误差章节把近似过程和精确过程放在同一条布朗驱动下，比较它们是否靠得近。但模拟有时只为了算某个终点读数的平均值，例如长时间重复实验后得到的平均位移。此时两条路径即使没有贴合，统计量的正负误差仍可能在平均中抵消。弱误差就是比较这种期望，而不是比较样本轨迹。本章对标量扩散分别展开精确转移和 Euler–Maruyama 的一步转移，再用望远镜求和说明：在清楚列出的光滑条件下，每步二阶的小误差怎样累积成固定时域的一阶误差。

## 40.1　先把精确步和近似步写成算子

考虑 $dX_t=b(X_t)\,dt+\sigma(X_t)\,dW_t$，定义精确半群 $P_t f(x)=\mathbb E_x f(X_t)$。一步 Euler 转移为

$$
Q_h f(x)=\mathbb E f\bigl(x+b(x)h+\sigma(x)\sqrt h\,G\bigr),
\qquad G\sim\mathcal N(0,1).
$$

生成元为 $Lf=bf'+\tfrac12\sigma^2 f''$。为以下估计，先取 $b,\sigma,f\in C_b^6$，即函数与至多六阶的连续导数有界。常系数也包含在内。下一节累积到固定终点时，还会明确要求 $P_t f$ 的相应导数在所用时间段上一致可控。

对 Euler 步令 $\delta=bh+\sigma\sqrt hG$，这里的 $b,\sigma$ 均取在 $x$。将 $f(x+\delta)$ 展开到五阶，余项的绝对期望由常数乘 $\mathbb E|\delta|^6=O(h^3)$ 控制。前四个矩给出的非高阶部分是

$$
\begin{aligned}
\mathbb E\delta&=bh,\\
\mathbb E\delta^2&=\sigma^2h+b^2h^2,\\
\mathbb E\delta^3&=3b\sigma^2h^2+O(h^3),\\
\mathbb E\delta^4&=3\sigma^4h^2+O(h^3).
\end{aligned}
$$

五阶矩也为 $O(h^3)$：如果有五个高斯因子，期望为零；非零项至多含四个，至少还要乘一个漂移因子 $bh$。于是

$$
Q_h f=f+hLf+h^2\mathcal A f+O(h^3),\qquad
\mathcal A f=\tfrac12 b^2 f''+\tfrac12 b\sigma^2 f'''+\tfrac18\sigma^4 f^{(4)} .
$$

精确步则由 Dynkin 公式连续应用三次得到

$$
P_h f=f+hLf+\tfrac12 h^2L^2f+O(h^3).
$$

具体地，先写 $P_hf=f+\int_0^hP_uLf\,du$，再用同一公式展开 $P_uLf$ 与展开中出现的 $P_vL^2 f$；剩下的三重积分由 $\|L^3 f\|_\infty h^3/6$ 控制。两个展开在一阶相等；从二阶起，精确步的 $L^2f$ 会对系数 $b,\sigma$ 再求导，而一步 Euler 的 $\mathcal A f$ 把它们冻结在旧位置，所以一般有差别。

## 40.2　每步二阶，固定终点只有一阶的总误差

**命题 40.1（光滑读数的 Euler 弱一阶）。** 固定 $T>0$，设 $h=T/n$，并假设 $\sup_{0\le t\le T}\|P_t f\|_{C_b^6}<\infty$。则

$$
\sup_x |Q_h^n f(x)-P_T f(x)|=O(h).
$$

**证明。** $P_h,Q_h$ 都是 Markov 转移算子，在上确界范数下不增大函数。按步换掉一个转移，得

$$
Q_h^n-P_h^n=\sum_{j=0}^{n-1}Q_h^j(Q_h-P_h)P_h^{n-1-j}.
$$

这个恒等式只需逐项抵消，不要求两个算子交换。令其作用于 $f$，中间的一步差有二阶上界；右边的测试函数 $P_h^{n-1-j}f=P_{(n-1-j)h}f$ 的光滑性由假设统一控制，左侧的 $Q_h^j$ 不增大范数。每项至多 $Ch^2$，总和至多 $CT h$。最后由半群性质 $P_h^n=P_T$。∎

这项结论只控制期望读数的偏差。要模拟单条路径、命中边界时刻，或者读数本身是尖锐的指示函数，不能直接沿用这份界。也不能由“弱误差只有一阶”推知两条路径之间的均方距离有相同阶。局部展开要看清所需导数与到达的终点，才知道自己正在比较哪一种误差。

## 习题

<div data-mb-exercise="ch40-ex01">

若 $b,\sigma$ 都是常数，证明 Euler 一步与精确一步完全同分布，并由对 $L$ 作两次作用核对 $\mathcal A=\tfrac12L^2$。

</div>

<div data-mb-exercise="ch40-ex02">

取 $b(x)=\sin x,\sigma(x)=1,f(x)=\cos x$。计算 $x=0$ 处的 $\mathcal A f$ 和 $\tfrac12L^2 f$。因此该处 $Q_hf-P_hf$ 的局部首项是多少？

</div>

<div data-mb-exercise="ch40-ex03">

直接展开 $n=2$ 时的望远镜算子和，验证即便 $Q_hP_h\ne P_hQ_h$，结论仍成立。说明为什么一般情况下误差不能写成 $n(Q_h-P_h)$。

</div>

<div data-mb-exercise="ch40-ex04">

若只希望估计 $\mathbb P(X_T>a)$，此处的证明能否给出 $O(h)$ 的偏差？指出具体在哪一步失去适用性。

</div>

<div data-mb-exercise="ch40-ex05">

从正态矩直接算出 $\mathbb E\delta^4$ 的全部项，并解释为什么没有 $h^{5/2}$ 或 $h^{7/2}$ 项。

</div>
