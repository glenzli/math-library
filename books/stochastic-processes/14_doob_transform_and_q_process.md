# 第十四章　知道它能活到很久以后，眼前的跳转会怎样变

上一章在时刻 $t$ 查看尚未报废的设备。现在改问：如果提前知道它能活到一个很远的时刻 $T$，那么它刚开始怎么跳？同样是「未吸收」的条件，查看窗终点与查看很长轨迹的内部会给出两张不同的比例表。先修为[第十三章](13_quasi_stationarity_in_finite_ctmc.md)的主特征向量和矩阵渐近。

## 14.1 从远期限条件得到一张保守的转移表

沿用上一章的 $Q,K_t,\lambda,\nu,h$。令 $H=\operatorname{diag}(h)$，定义
$$
\widetilde K_t(i,j)
=e^{\lambda t}\frac{h_j}{h_i}K_t(i,j),
\qquad
\widetilde K_t=e^{\lambda t}H^{-1}K_tH.
$$
因为 $K_t h=e^{-\lambda t}h$，每行和等于 $1$；相似变换与指数因子保留半群性质。这个把次概率半群变成保守半群的构造称为 **Doob $h$ 变换**。求 $t=0$ 的导数，得到生成元
$$
\widetilde Q=H^{-1}QH+\lambda I .
$$
活状态间原有的正速率乘以 $h_j/h_i$，保留同样的边，但不再有通往吸收态的边。这不是简单删掉一行或把各行对角元恢复到零和：跳转速率本身已经改变。

**定理 14.1（固定观察窗的条件极限）。** 从 $i$ 出发固定观察窗 $[0,s]$，令 $T\to\infty$。原过程在 $\{\tau>T\}$ 条件下，于该窗中的路径律在全变差下趋于以 $\widetilde K_t$ 为转移半群的链的路径律。这条链也称为 Q 过程。

**证明。** 对窗口内任一事件 $A$，$T>s$ 时，Markov 性给
$$
\Pr_i(A\mid\tau>T)
=\mathbb E_i\left[\mathbf1_{A,\tau>s}
 \frac{(K_{T-s}\boldsymbol1)(X_s)}{(K_T\boldsymbol1)(i)}\right].
$$
由定理 13.1，活状态 $j$ 对应的这个比值趋于 $e^{\lambda s}h_j/h_i$；状态有限，收敛对 $j$ 一致，因此事件概率的差也对所有事件 $A$ 一致。对任意给定的一串有序观察时刻，把各段 $K_t$ 乘起来并将末端权重乘上。把权重拆到每段，$h_j/h_i$ 中间相消、指数相乘，恰好得到 $\widetilde K$ 的各段转移。对于有限状态、有限速率的右连续跳跃路径，有限维分布决定窗内路径律，故极限正是所述 Q 过程。 $\square$

这一结论先固定窗长 $s$，再让 $T$ 增大；没有说任意跟着 $T$ 一起伸长的窗口全路径仍满足同一近似。更一般吸收过程中的 Q 过程与收敛条件，见 [Champagnat 与 Villemonais](https://arxiv.org/abs/1404.1349)。

## 14.2 轨迹内部与生存截止处有不同分布

**命题 14.2（固定截止前间隔与内部极限）。** Q 过程的唯一平稳分布为 $\pi_j=\nu_j h_j$。从任一活起点 $i$ 出发，若 $s,T-s\to\infty$，则
$\Pr_i(X_s=j\mid\tau>T)\to\pi_j$。若改取 $s=T-u$，$u\ge0$ 固定，则
$$
\Pr_i(X_{T-u}=j\mid\tau>T)\longrightarrow e^{\lambda u}\nu_j(K_u\boldsymbol1)(j).
$$

**证明。** $\nu h=1$ 给 $\sum_j\pi_j=1$，行向量 $\pi=\nu H$ 满足
$\pi\widetilde K_t=e^{\lambda t}\nu K_tH=\nu H$。又因保留的活状态图不可约，平稳分布唯一。对原过程的单时刻条件概率，有
$$
\Pr_i(X_s=j\mid\tau>T)=
\frac{K_s(i,j)(K_{T-s}\boldsymbol1)(j)}{(K_T\boldsymbol1)(i)}.
$$
若两段都长，将定理 13.1 的主项分别代入：分子渐近为 $e^{-\lambda T}h_i\nu_jh_j$，分母渐近为 $e^{-\lambda T}h_i$，得内部极限。若第二段长度等于固定 $u$，只对 $K_{T-u}$ 与分母代入主项，得到最后一式。 $\square$

在刚到生存截止处（即 $u=0$），比例是 $\nu$。在距离截止和起点都很远的内部，比例是 $\nu_jh_j$；它把当前状态对未来生存的影响也计入。对例 13.2，变换后状态一到二的速率变为 $2$，反向变为 $1$，所以内部有 $2/3$ 的时间处在状态二，截止处却只有 $1/2$。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 写出例 13.2 的 $\widetilde Q$，用流量平衡求 $\pi$，并与 $\nu_jh_j$ 核对。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 若所有活状态的杀死率都等于 $\kappa>0$，活状态间保守生成元为 $G$，证明变换后半群正好是 $e^{tG}$，而准平稳与 Q 过程的平稳分布相同。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 对例 13.2，求生存条件下观察到 $T-u$ 时，令 $T$ 趋于无穷后两个活状态的概率。核对 $u=0$ 与随后 $u\to\infty$ 的结果。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 若存在正向量 $m$ 使 $m_iq_{ij}=m_jq_{ji}$（$i\ne j$），证明 Q 过程对权重 $m_ih_i^2$ 可逆，并说明归一化后的权重是什么分布。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 从例 13.2 的状态一出发，求在条件 $\tau>T$ 下整个固定前窗口 $[0,s]$ 一直没有离开状态一的概率极限。将它与原过程无条件的同一事件进行比较。

</div>
