# 第十六章　不打折以后，怎样同时得到平均成本和状态偏差

如果设备要连续服役许多年，管理者可能只关心稳定运行后一小时平均花多少，却也想知道：今天恰好从故障开始，需要比从正常开始多准备多少预算？这两个量不能从同一张折现值表上直接读取。第一个量与时间长度一起增长；第二个量只比较两个起点的累计差。本章为连续时间模型给出一个可核对的混合条件，在该条件下构造平均成本和偏差，并说明折现率趋于零时该怎样分别从值表中读出它们。

## 16.1　用共同的一截概率控制起点的影响

沿用[第十五章](15_finite_ctmdp_discounted_uniformization.md)的有限状态、有限动作、成本率 $c$、速率 $\Lambda$ 和统一转移 $P^a$。进一步假设存在概率分布 $\nu$ 与常数 $0<\epsilon\le1$，对每个合法 $(i,a)$ 都有
$$
P^a_{ij}\ge\epsilon\nu_j\qquad(j\in E).
$$
也就是说，无论从哪一行抽样，都可把 $\epsilon$ 的概率交给同一张分布表。若每列先取各行最小值，得到 $m_j=\min_{i,a}P^a_{ij}$，则最大可用的 $\epsilon$ 就是 $\sum_jm_j$：必有 $\epsilon\nu_j\le m_j$，而和为正时取 $\nu_j=m_j/\sum_km_k$ 即可。这是易检验的充分条件，不是所有连续时间平均控制问题的必要条件。

定义算子
$$
(T_0w)(i)=\min_{a\in A_i}\left\{\frac{c_i(a)}{\Lambda}+\sum_jP^a_{ij}w(j)\right\},
\qquad
\|w\|_{\rm sp}=\max_i w(i)-\min_i w(i).
$$
此处 $c_i(a)/\Lambda$ 是钟响之间按时间积分的未折现一期期望成本，不是单位时间成本。算子满足 $T_0(w+k\mathbf 1)=T_0w+k\mathbf 1$。令 $d=u-w$，将 $P^a_{ij}$ 拆为共同部分 $\epsilon\nu_j$ 与非负余量；后者的总质量为 $1-\epsilon$。每个候选动作造成的增量都在
$$
\left[\epsilon\sum_j\nu_j d(j)+(1-\epsilon)\min_jd(j),\
      \epsilon\sum_j\nu_j d(j)+(1-\epsilon)\max_jd(j)\right].
$$
取两个最小式之差也落在这个区间：对两个集合逐项比较上下界即可。这一段对所有状态相同，故
$$
\|T_0u-T_0w\|_{\rm sp}\le (1-\epsilon)\|u-w\|_{\rm sp}.
$$
这跟[第四章](04_average_bellman_span_contraction.md)离散时间下的收缩是同一个机制，但之后要把每轮成本换回单位时间。

## 16.2　平均成本与偏差方程

固定参考状态 $i_*$。在 $w(i_*)=0$ 的向量空间，跨度是范数，因为零跨度的向量只能是常数，而归一后这个常数只能是零。归一算子 $\widetilde T_0w=T_0w-(T_0w)(i_*)\mathbf1$ 有同样的收缩系数，因此有唯一的归一不动点 $h$。写 $(T_0h)(i_*)=g/\Lambda$；由 $T_0h=h+(g/\Lambda)\mathbf1$ 等价得到
$$
g=\min_{a\in A_i}\{c_i(a)+Q^ah(i)\},\qquad i\in E.
$$
$h$ 叫偏差，换参考状态只会改变它的公共常数；$g$ 是单位时间的平均成本，而不是每轮的 $g/\Lambda$。

为什么 $g$ 是最优的？因任一动作都满足 $c_i(a)+Q^ah(i)\ge g$，对任一可预测策略使用不带折息的期望漂移公式可得
$$
\mathbb E_i^A\int_0^T c_{X_{t-}}(A_t)\,dt\ \ge\ Tg+h(i)-\mathbb E_i^A h(X_T).
$$
对每个状态固定取得最小值的动作则处处取等。后一项的绝对影响不超过 $\|h\|_{\rm sp}$，所以任意策略的长期期望平均成本的下极限至少是 $g$；上述固定规则的平均成本有极限且等于 $g$，对所有初始状态成立。这是期望平均的结论，并未把不同样本路径的长期表现认作完全相同。

## 16.3　折现率趋零：把公用的大数去掉

令 $w_\rho=g\mathbf1/\rho+h$。因生成元杀掉常数，上一节给出的 Bellman 残差恰是 $-\rho h$。第十五章的残差上界立即推出
$$
\|v_\rho-g\mathbf1/\rho-h\|_\infty\le\|h\|_\infty,\qquad
\|\rho v_\rho-g\mathbf1\|_\infty\le 2\rho\|h\|_\infty.
$$
特别地，$\rho v_\rho$ 一致趋于常数 $g$。第一条有界误差本身却不足以说明值表去常数后会趋于 $h$；要为这件事再用一次跨度收缩。

仍记 $\beta=\Lambda/(\Lambda+\rho)$，则 $T_\rho=\beta T_0$。令 $h_\rho=v_\rho-v_\rho(i_*)\mathbf1$，由不动点方程减去参考状态的值，得到 $h_\rho=\beta\widetilde T_0 h_\rho$。因此
$$
\begin{aligned}
\|h_\rho-h\|_{\rm sp}
&\le \beta(1-\epsilon)\|h_\rho-h\|_{\rm sp}+(1-\beta)\|h\|_{\rm sp},\\
\|h_\rho-h\|_{\rm sp}
&\le\frac{1-\beta}{1-\beta(1-\epsilon)}\,\|h\|_{\rm sp}.
\end{aligned}
$$
分母趋于 $\epsilon>0$，并且两张偏差表都在同一参考态取零，所以也有最大范数收敛。这个结论指的是相对值；一般不能直接把 $v_\rho-g/\rho$ 的绝对常数当作按 $i_*$ 归一的偏差。是否存在一个在所有充分小的正折现率下都最优的固定规则，也不是这里的收缩证明所回答的问题。

## 习题

<div data-mb-exercise="ch16-ex01">

**16.1** 用两状态模型 $q_{01}=2,q_{10}=1,c_0=0,c_1=1$。以状态 $0$ 为参考，直接解出单位时间平均成本与偏差。

</div>

<div data-mb-exercise="ch16-ex02">

**16.2** 改为上一章 15.2 的快慢修模型。求 $g$ 和 $h(1)$（取 $h(0)=0$），并检查选中的维修动作真的是两种成本式中较小者。

</div>

<div data-mb-exercise="ch16-ex03">

**16.3** 对 16.2 用 $\Lambda=3$。求三张合法行共同包含的最大 $\epsilon$ 与一个相应的 $\nu$，并给跨度收缩系数上界。若去掉快修动作，结果怎样改变？

</div>

<div data-mb-exercise="ch16-ex04">

**16.4** 对 16.1 让折现率 $\rho$ 取任意正数，解出 $v_\rho$。验证 $\rho v_\rho$ 和 $v_\rho(1)-v_\rho(0)$ 的极限，并判断 $v_\rho(0)-g/\rho$ 是否趋于零。

</div>

<div data-mb-exercise="ch16-ex05">

**16.5** 两个状态都是吸收态，成本率分别为 $0$ 和 $1$。说明哪个结论不能保留，指出共同概率条件在何处失效。

</div>
