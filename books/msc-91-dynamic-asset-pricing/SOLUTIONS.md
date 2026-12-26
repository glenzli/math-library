# 习题解答

## 第一章

<div data-mb-solution="asset-local-price-and-holdings-answer" data-mb-for="asset-local-price-and-holdings">

**练习 1.1 解。** $R_0=1$ 且 $9<10<13$，故 $q=(10-9)/(13-9)=1/4$。两期末目标相减得 $\Delta=(5-1)/(13-9)=1$，用低价后继计算得 $\beta=1-9=-8$。成本 $\beta+10\Delta=2$。代回可核对两个财富 $-8+13=5$、$-8+9=1$，也可用加权值 $5/4+3/4=2$ 核对成本。

</div>

<div data-mb-solution="asset-equality-arbitrage-answer" data-mb-for="asset-equality-arbitrage">

**练习 1.2 解。** 银行增长后的资产价格为 $R_tS_t=12$，恰等于较高后继价格。卖空一份风险资产，所得 $10$ 全部购入银行资产，即取 $\Delta=-1,\beta=10$。在当前节点成本为零，两个下一期财富是 $12-12=0$、$12-8=4$。若该节点是中间节点，先在全树上持零，到达该节点才开仓，未到达的路径仍持零。下一期将得到的 $0$ 或 $4$ 全部存入银行，终值非负且有历史的终值严格正。每次调仓都只用了该节点的已有财富。

</div>

<div data-mb-solution="asset-anticipation-invalid-answer" data-mb-for="asset-anticipation-invalid">

**练习 1.3 解。** 零初始成本要求 $\beta_0=-10\Delta_0$。先看结果再取符号，会在上涨路径得到 $12-10=2$，在下跌路径得到 $-8+10=2$。可预测策略必须在根选同一个 $\Delta_0$，它在两叶的财富是 $2\Delta_0,-2\Delta_0$。若二者都为 $2$，就要求 $\Delta_0=1$ 与 $\Delta_0=-1$ 同时成立，故无解。

</div>

<div data-mb-solution="asset-rebalance-cash-answer" data-mb-for="asset-rebalance-cash">

**练习 1.4 解。** 到达时刻 $1$ 时已有财富为 $4\cdot2+1\cdot6=14$。新持仓成本等式是 $2\beta_1+2\cdot6=14$，因此 $\beta_1=1$。两个后继财富分别为 $3+2\cdot11=25$、$3+2\cdot7=17$。贴现财富在时刻 $1$ 为 $14/2=7$，贴现资产价格为 $6/2=3$。用增量式，两个后继的贴现财富是 $7+2(11/3-3)=25/3$ 与 $7+2(7/3-3)=17/3$，与上述财富除以 $B_2$ 一致。

</div>

<div data-mb-solution="asset-identical-successor-prices-answer" data-mb-for="asset-identical-successor-prices">

**练习 1.5 解。** 对任一初始持仓，两叶的终值都等于
$$
\beta_0 B_1+\Delta_0 R_0S_0=R_0(\beta_0B_0+\Delta_0S_0)=R_0V_0.
$$
零初始财富只能得到零终值，所以无套利。两叶支付必须相同才能复制，任意常数支付 $h$ 都可持有 $h/B_1$ 份银行资产复制。贴现资产价格两叶都等于 $S_0/B_0$，任何在两叶均取正权的分布都是等价鞅测度，集合可写为 $\{(q,1-q):0<q<1\}$。

</div>

## 第二章

<div data-mb-solution="dynamic-european-call-answer" data-mb-for="dynamic-european-call">

**练习 2.1 解。** 叶子 $UU,UD,DU,DD$ 的支付依次为 $(12,0,0,0)$。由 $q=1/3$ 得 $V_U=4,V_D=0,V_0=4/3$。在 $U$，风险资产持仓为 $12/(16-4)=1$，在低价子叶财富为零，所以银行持仓为 $-4$。在 $D$，两叶都付零，两个持仓均为零。在根，
$$
\Delta_0=\frac{4-0}{8-2}=\frac23,\qquad
\beta_0=0-\frac23\cdot2=-\frac43.
$$
根的成本为 $-4/3+(2/3)4=4/3$，在两个第一层节点分别带来 $4$ 和 $0$，因此能够购入对应的新组合。

</div>

<div data-mb-solution="dynamic-paid-later-first-branch-answer" data-mb-for="dynamic-paid-later-first-branch">

**练习 2.2 解。** 第一层以后的目标支付已经在第一步确定。因为银行价格恒为 $1$，在 $U$ 可以持有一份银行资产以确保期末财富 $1$，在 $D$ 保持零。所需的第一层财富分别是 $1,0$。根持仓由两条方程给出 $\Delta_0=1/(8-2)=1/6$、$\beta_0=0-2/6=-1/3$，根成本是 $-1/3+4/6=1/3$。到 $U$ 的财富 $-1/3+8/6=1$ 恰好为银行份额的成本，到 $D$ 的财富为零。

</div>

<div data-mb-solution="dynamic-path-conditional-weights-answer" data-mb-for="dynamic-path-conditional-weights">

**练习 2.3 解。** 银行增长比为 $1$，所以根与两个第一层节点的向上权重为
$$
q_0=\frac{4-3}{6-3}=\frac13,\qquad
q_U=\frac{6-4}{9-4}=\frac25,\qquad
q_D=\frac{3-2}{5-2}=\frac13.
$$
按 $UU,UD,DU,DD$ 的顺序，沿枝相乘给出概率 $2/15,1/5,2/9,4/9$。总和为一，且两期权重会随节点变化。对给定支付，价格为 $1\cdot(1/5)+2\cdot(2/9)=29/45$，也可分别在 $U,D$ 先求 $3/5$、$2/3$，再用根权重加总。

</div>

<div data-mb-solution="dynamic-affine-incomplete-payoff-answer" data-mb-for="dynamic-affine-incomplete-payoff">

**练习 2.4 解。** 在 $U$，目标恰为各后继风险资产价格的一半，持有 $\Delta_U=1/2$、$\beta_U=0$ 即可同时复制，所需财富为 $4$。在 $D$ 持零。根将两个后继财富 $(4,0)$ 复制出来，需要 $(\beta_0,\Delta_0)=(-4/3,2/3)$，其成本为 $4/3$。对任意允许的 $r$，在 $U$ 条件期望为 $2r+4(1-2r)+6r=4$。再乘进入 $U$ 的权重 $1/3$，得到相同成本 $4/3$。

</div>

<div data-mb-solution="dynamic-incomplete-price-endpoints-answer" data-mb-for="dynamic-incomplete-price-endpoints">

**练习 2.5 解。** 若根价格为零，买入一份合约便有零成本、每条路径终值非负，且在中间叶子支付为正。若根价格为 $1/3$，取到期支付 $J=\mathbf 1_{\{\text{第一步为 }U\}}$。尽管 $U$ 现在有三个后继，一份银行资产仍在每个后继恰付 $1$。第一层所需财富为 $(1,0)$，根复制与练习 2.2 相同，成本为 $1/3$。卖出一份给定合约 $H$ 并买入复制 $J$ 的策略，总初始成本为零，终值 $J-H$ 处处非负，在 $U$ 的低价和高价叶子上各为 $1$。两种情况下均得到套利。

</div>

## 第三章

<div data-mb-solution="american-change-strike-answer" data-mb-for="american-change-strike">

**练习 3.1 解。** 根的立即支付为 $0$，$U,D$ 的立即支付分别为 $0,2$，到期的四项支付为 $(0,0,0,3)$。在 $U$，继续价值为零，因此出现接触。在 $D$，继续价值为 $(0+3)/(2\cdot5/4)=6/5$，立即支付更大。美式根价值为 $(0+2)/(2\cdot5/4)=4/5$，大于根的立即支付，所以首次接触规则等到时刻 $1$，并在 $U$ 和 $D$ 都行权。在 $U$ 等到时刻 $2$ 也给出同样的零支付。欧式根价值为 $(0+6/5)/(2\cdot5/4)=12/25$。

</div>

<div data-mb-solution="american-reserve-single-step-answer" data-mb-for="american-reserve-single-step">

**练习 3.2 解。** 在根 $q=(4-2)/(6-2)=1/2$，银行价格各为一，所以 $C_0=2$，$W_0=\max(3,2)=3$。首次接触在根，立即行权最优。若持有人没有在根行权，卖方策略应保留 $D_0=W_0-C_0=1$ 份银行资产，再覆盖 $(4,0)$。于是期末财富目标为 $(5,1)$，解方程得 $\Delta=(5-1)/(6-2)=1$，$\beta=1-2=-1$。成本为 $-1+4=3$，若仍持有到期，财富分别为 $-1+6=5$、$-1+2=1$，覆盖给定支付。

</div>

<div data-mb-solution="american-nodewise-lower-bound-answer" data-mb-for="american-nodewise-lower-bound">

**练习 3.3 解。** 在末期，任意卖方超复制满足 $\widehat V_T\ge Z_T=W_T$。若下一层已经有 $\widehat V_{t+1}\ge W_{t+1}$，由贴现财富的鞅性可知
$$
\widehat V_t=\mathbb E_Q[\widehat V_{t+1}\mid\mathcal F_t]\ge C_t.
$$
超复制也要求 $\widehat V_t\ge Z_t$，合起来是 $\widehat V_t\ge\max(Z_t,C_t)=W_t$。有限向后归纳给出全树结论。若某节点 $W_t>C_t$，而卖方全部可用的贴现财富是 $W_t$，只复制两个下一期 $W_{t+1}$ 的持仓成本为 $C_t$。当前有严格正的差额 $W_t-C_t$。若把差额直接移出组合，调仓前后的财富相差 $B_t(W_t-C_t)$，违反自融资条件。增持 $W_t-C_t$ 份银行资产可把资金留在组合中。

</div>

<div data-mb-solution="american-clairvoyant-rule-answer" data-mb-for="american-clairvoyant-rule">

**练习 3.4 解。** 在 $U,D$，$Z_1$ 分别是 $0,12/5$。四叶的 $Z_2$ 按 $UU,UD,DU,DD$ 排列为 $0,16/25,16/25,64/25$。拟议规则在 $UU$ 和 $DU$ 的历史上于时刻 $1$ 行权，在 $UD$ 和 $DD$ 推迟至时刻 $2$。因此 $\{\tau\le1\}=\{UU,DU\}$，它把时刻 $1$ 同一节点的不同后继分开，故不属于 $\mathcal F_1$，这不是停时。沿四叶等权平均得到
$$
\frac14\left(0+\frac{16}{25}+\frac{12}{5}+\frac{64}{25}\right)=\frac75.
$$
它比合法首次接触规则的 $34/25$ 高 $1/25$。增加的值依赖时刻 $1$ 尚未可知的最终节点。

</div>

<div data-mb-solution="american-zero-interest-put-answer" data-mb-for="american-zero-interest-put">

**练习 3.5 解。** 由于 $G_{t+1}\ge K-S_{t+1}$ 且 $G_{t+1}\ge0$，条件平均至少为 $K-S_t$ 和 $0$ 中的较大者。这里用了无贴现时的鞅条件 $\mathbb E_Q[S_{t+1}\mid\mathcal F_t]=S_t$。所以 $\mathbb E_Q[G_{t+1}\mid\mathcal F_t]\ge G_t$。由末期条件 $W_T=G_T$ 向后归纳，若 $W_{t+1}=\mathbb E_Q[G_T\mid\mathcal F_{t+1}]$，则
$$
C_t=\mathbb E_Q[G_T\mid\mathcal F_t]\ge\mathbb E_Q[G_{t+1}\mid\mathcal F_t]\ge G_t.
$$
第一处不等式可由逐层条件平均反复应用前述一步不等式得到。故 $W_t=C_t=\mathbb E_Q[G_T\mid\mathcal F_t]$，归纳成立。特别是 $W_0=\mathbb E_Q G_T$，所以合法停时 $\tau=T$ 达到定理 3.1 的最大值。

</div>
