# 第十七章　两次带噪查询，为什么还要给最坏对手另记一本账

预测和校正只能查询带噪算子时，最容易误用的是「噪声均值为零」。固定某个对手点，它确实常常可以消掉一项；但 Minty 缺口允许看完整次运行后再挑对手，这个消法就不成立。本章给噪声建一条仅在证明中使用的近端序列，把依赖未知对手的随机项变成第二笔可以相消的账，从而得到真正对缺口上确界有效的期望界。

## 17.1 明确第二次查询知道了什么

沿用第十六章假设、Bregman 距离和近端映射。在第 $t$ 轮，第一份误差记为 $\xi_t$、第二份记为 $\zeta_t$，执行
$$
w_t=P_{z_t}\bigl(\eta_t(F(z_t)+\xi_t)\bigr),\qquad
z_{t+1}=P_{z_t}\bigl(\eta_t(F(w_t)+\zeta_t)\bigr).
\tag{17.1}
$$
令 $\mathcal F_t$ 表示进入这一轮前的全部信息，令 $\mathcal G_t$ 还包含第一份查询。于是 $z_t$ 对 $\mathcal F_t$ 可测，$w_t$ 对 $\mathcal G_t$ 可测；两份查询都包含在下一轮信息中。假设
$$
\begin{gathered}
\mathbb E[\xi_t\mid\mathcal F_t]=0,\qquad
\mathbb E[\|\xi_t\|_*^2\mid\mathcal F_t]\le\sigma_1^2,\\
\mathbb E[\zeta_t\mid\mathcal G_t]=0,\qquad
\mathbb E[\|\zeta_t\|_*^2\mid\mathcal G_t]\le\sigma_2^2 .
\end{gathered}
\tag{17.2}
$$
第一份误差在本证明中只用二阶矩界。第二份的中心化要在已经知道预测点的信息下成立；不要求两份噪声向量在无条件意义下独立。步长确定且 $0<\eta_t\le 1/(2L)$，所以加权平均的分母 $S_N=\sum_{t<N}\eta_t$ 不是随机量。

**命题 17.1（一次带噪步的误差分解）。** 对每个 $u\in K$ 有
$$
\begin{aligned}
\eta_t\langle F(w_t),w_t-u\rangle
\le{}&D_\psi(u,z_t)-D_\psi(u,z_{t+1})
+\eta_t^2\|\zeta_t-\xi_t\|_*^2
+\eta_t\langle\zeta_t,u-w_t\rangle .
\end{aligned}
\tag{17.3}
$$

**证明。** 在式（16.3）取 $g,h$ 为两次实际查询乘以步长。设 $a=\|w_t-z_t\|$、$b=\|w_t-z_{t+1}\|$。$F$ 本身变化的误差至多 $\eta_t L a b\le(a^2+b^2)/4$，噪声差带来的误差至多
$$
\eta_t\|\zeta_t-\xi_t\|_* b\le b^2/4+\eta_t^2\|\zeta_t-\xi_t\|_*^2 .
$$
两个负 Bregman 项至少扣除 $(a^2+b^2)/2$，所以可吸收上述平方项。左边要从 $F(w_t)+\zeta_t$ 改回 $F(w_t)$，因此右边另有 $\eta_t\langle\zeta_t,u-w_t\rangle$，符号如式（17.3）。

固定 $u$ 时，式（17.3）的末项在条件期望中为零。但如果将 $u$ 换成最大化缺口的随机点，它可能知道 $\zeta_t$，不能直接把这项从上确界中删除。

## 17.2 一条只在证明中使用的辅助序列

取 $v_0=z_0$，定义 $v_{t+1}=P_{v_t}(-\eta_t\zeta_t)$。这是分析用的序列，不是算法步骤；实际算法不需要知道 $\zeta_t$ 本身。$v_t$ 在第 $t$ 轮开始时已经可测。对任意 $u$，式（16.1）给
$$
\begin{aligned}
\eta_t\langle\zeta_t,u-v_t\rangle
&=\eta_t\langle\zeta_t,u-v_{t+1}\rangle
 +\eta_t\langle\zeta_t,v_{t+1}-v_t\rangle\\
&\le D_\psi(u,v_t)-D_\psi(u,v_{t+1})
 +\tfrac12\eta_t^2\|\zeta_t\|_*^2 .
\end{aligned}
\tag{17.4}
$$
最后一步把 $D_\psi(v_{t+1},v_t)\ge\tfrac12\|v_{t+1}-v_t\|^2$ 与 Young 不等式合并。这里选择负号，是因为要控制的是配对 $\langle\zeta_t,u-v_t\rangle$。

**定理 17.2（对缺口上确界取期望）。** 对式（17.1）与假设（17.2），有
$$
\mathbb E[G(\bar w_N)]
\le
\frac{2\Omega_0+(2\sigma_1^2+\tfrac52\sigma_2^2)\sum_{t<N}\eta_t^2}{S_N},
\tag{17.5}
$$
其中 $\bar w_N=S_N^{-1}\sum_{t<N}\eta_t w_t$、$\Omega_0=\sup_{u\in K}D_\psi(u,z_0)$。若两份误差共用上界 $\sigma>0$，固定步长取
$$
\eta=\min\left\{\frac1{2L},\frac{2\sqrt{\Omega_0}}{3\sigma\sqrt N}\right\}
$$
（$\Omega_0>0$），则
$$
\mathbb E[G(\bar w_N)]\le \frac{4L\Omega_0}{N}+6\sigma\sqrt{\frac{\Omega_0}{N}}.
\tag{17.6}
$$

**证明。** 将式（17.3）末项拆成 $\eta_t\langle\zeta_t,u-v_t\rangle+\eta_t\langle\zeta_t,v_t-w_t\rangle$，对第一项用式（17.4）。对左边用单调性把 $F(w_t)$ 换成 $F(u)$ 的下界。对时间求和，两个序列的距离差各自相消，终值非负可去掉。所得不等式逐次运行对**所有** $u$ 成立；初值距离各不超过 $\Omega_0$ 后，右侧不再有 $u$。于是可以先对 $u$ 取上确界，得到
$$
S_NG(\bar w_N)
\le2\Omega_0+
\sum_{t<N}\eta_t^2\left(\|\zeta_t-\xi_t\|_*^2+\tfrac12\|\zeta_t\|_*^2\right)
+\sum_{t<N}\eta_t\langle\zeta_t,v_t-w_t\rangle.
$$
最后一和的系数 $v_t-w_t$ 由 $\mathcal G_t$ 决定，取条件期望便为零。紧的 $K$ 与二阶矩界保证各项可积，$G$ 由在紧集上的连续表达式取最大值而可测。用 $\|\zeta_t-\xi_t\|_*^2\le 2\|\xi_t\|_*^2+2\|\zeta_t\|_*^2$，得到式（17.5）。固定步长时上界为 $2\Omega_0/(N\eta)+(9/2)\sigma^2\eta$；代入所选 $\eta$，第一项至多 $4L\Omega_0/N+3\sigma\sqrt{\Omega_0/N}$，第二项至多 $3\sigma\sqrt{\Omega_0/N}$。若 $\Omega_0=0$，强凸下界使 $K$ 为单点，缺口为零；若 $\sigma=0$，回到第十六章的确定性结论即可。

两个项有不同来历：无噪时距离账产生 $N^{-1}$，而有噪时若把步长固定得太大，$O(\sigma^2\eta)$ 不会随 $N$ 消失。这个证明给期望上界，并未把二阶矩假设偷换成指数尾假设。方法及更一般的随机分析见 [Juditsky、Nemirovski 与 Tauvel](https://arxiv.org/abs/0809.0815)。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 令 $\zeta=\pm1$ 等概率，$U=[-1,1]$。比较 $\sup_{u\in U}\mathbb E[\zeta u]$ 和 $\mathbb E[\sup_{u\in U}\zeta u]$。解释这在证明中反对哪一步。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在 $K=[-2,2]$、欧氏距离、$F(z)=z$、$z_0=0$ 下，取第一份误差是等概率 $\pm1$，并将同一抽样误差复用于第二次。用 $0<\eta\le1/2$ 算出预测点，检查（17.2）的第二次查询条件以及 $\mathbb E[\zeta_0(0-w_0)]$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 在无约束的欧氏情形，对固定向量 $\zeta$ 求 $P_v(-\eta\zeta)$，并证明式（17.4）在该步取等。若将近端参数误用成 $+\eta\zeta$，距离差对应的配对符号会怎样变？

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 若对偶范数来自内积，利用条件中心化改进（17.5）的方差常数。证明不需要假定两次误差无条件独立。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 在上一题的内积情形，两次查询分别平均 $b_1,b_2$ 个条件独立且中心化的样本，各单样本二阶矩至多 $\sigma^2$。固定每轮样本预算 $b_1+b_2=B$，先按正实数计算最佳样本比例，再说明整数情形如何选择。只优化（17.5）改进版的方差项。

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
