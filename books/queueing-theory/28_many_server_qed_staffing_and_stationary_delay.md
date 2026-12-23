# 第二十八章　服务台多起来，留多少备用才不浪费

有一个办事大厅，来客和服务台都加倍。若仍按固定比例多留空台，闲着的人手会增加得很快；若永远只加一两个备用台，遇到忙起来的时候又经常要等。这里用 $M/M/s$ 排队把两个目标分开：顾客遇到等待的概率能否维持在一个有意义的水平，真正要等的时间又能否不断缩短。答案中的备用量不是与规模成正比，而是与规模的平方根成正比。这个结论从精确的有限台数公式推出，并不先假定等待分布是正态的。

## 28.1　把 Erlang C 写成 Poisson 的一个尾部和一个单点

考虑先到先服务、无限等候空间的 $M/M/s$。$s$ 个服务台各以速率 $\mu>0$ 服务，到达率为 $\lambda_s<s\mu$。令 $R_s=\lambda_s/\mu$ 为提供负荷，$\rho_s=R_s/s$。以 $N_s$ 表示稳态系统内总人数，$W_s$ 表示稳态到达顾客的排队时间（不含自己的服务时间），$C_s=\Pr(N_s\ge s)$。沿用[第四章](04_mmc_delay_probability.md)的出生–死亡稳态权重与到达观察约定。

**命题 28.1（精确延迟律）。** 若 $B_s\sim\operatorname{Poisson}(R_s)$，则
$$
C_s=\left(1+(1-\rho_s)\,
\frac{\Pr(B_s\le s-1)}{\Pr(B_s=s)}\right)^{-1}.
\tag{28.1}
$$
且对 $t\ge0$，
$$
\Pr(W_s>t)=C_s e^{-(s\mu-\lambda_s)t}.
\tag{28.2}
$$
所以等待时间有一个在零处的质量 $1-C_s$；条件于确实等候，等待为参数 $s\mu-\lambda_s$ 的指数时间。

**证明。** 归一化前，人数 $k<s$ 的权重为 $R_s^k/k!$，人数 $s+j$ 的权重为 $(R_s^s/s!)\rho_s^j$。全忙区权重之和为 $(R_s^s/s!)/(1-\rho_s)$，未全忙区总权重为 $\sum_{k=0}^{s-1}R_s^k/k!$；两者相除并乘 Poisson 的公共归一因子，给 (28.1)。由 Poisson 到达看到时间平均（PASTA），到达顾客等待的概率就是 $C_s$。在遇到 $s+j$ 人时，需等前方 $j+1$ 次服务完成才能进服务台。等候期间始终有 $s$ 台忙碌，指数无记忆性使这些相邻完成间隔是独立的 $\operatorname{Exp}(s\mu)$；后来到达者排在身后，不改变所需次数。给定等待，$j$ 的质量为 $(1-\rho_s)\rho_s^j$。因此其等待时间的 Laplace 变换在 $u\ge0$ 处是
$$
\sum_{j\ge0}(1-\rho_s)\rho_s^j
       \left(\frac{s\mu}{s\mu+u}\right)^{j+1}
=\frac{s\mu(1-\rho_s)}{s\mu(1-\rho_s)+u},
$$
即指数变换，得到 (28.2)。

## 28.2　平方根备用量把消失的两项放在同一尺度

令
$$
\beta_s=\frac{s-R_s}{\sqrt{s}}\longrightarrow\beta>0
$$
并记 $\phi,\Phi$ 为标准正态密度和分布函数。此时利用率 $1-\beta_s/\sqrt{s}$ 趋于一，但备用量 $s-R_s$ 仍与人数的自然波动一样大。

**定理 28.2（Halfin–Whitt 稳态延迟）。** 在上述尺度下，
$$
C_s\longrightarrow C(\beta)=
\left(1+\beta\frac{\Phi(\beta)}{\phi(\beta)}\right)^{-1},\qquad
\Pr(\sqrt{s}W_s>t)\longrightarrow C(\beta)e^{-\mu\beta t}\quad(t\ge0).
\tag{28.3}
$$
特别地，$\sqrt{s}\,\mathbb E W_s\to C(\beta)/(\mu\beta)$。

**证明。** 标准化的 Poisson 变量 $(B_s-R_s)/\sqrt{R_s}$ 趋于标准正态：其特征函数的对数是 $R_s(e^{iu/\sqrt{R_s}}-1-iu/\sqrt{R_s})\to-u^2/2$，故可用特征函数连续性定理。因为 $(s-1-R_s)/\sqrt{R_s}\to\beta$，有 $\Pr(B_s\le s-1)\to\Phi(\beta)$。单点质量还需要另一项计算。由 Stirling 公式，
$$
\sqrt{s}\Pr(B_s=s)
=(2\pi)^{-1/2}\exp[-R_s+s+s\log(R_s/s)](1+o(1))
\longrightarrow\phi(\beta),
$$
因为 $R_s/s=1-\beta_s/\sqrt{s}$，指数中首阶项抵消，留下 $-\beta_s^2/2+o(1)$。再用 $1-\rho_s=\beta_s/\sqrt{s}$，代入 (28.1) 得 $C_s$ 的极限。由 (28.2)，$\Pr(\sqrt{s}W_s>t)=C_s e^{-\mu\beta_s t}$，且精确平均等待是 $C_s/(\mu\beta_s\sqrt{s})$；直接取极限，不必从分布收敛推断矩收敛。

$C(\beta)$ 在 $\beta>0$ 上连续严格递减，端点从一降到零，因为 $\beta$、$\Phi(\beta)$ 与 $1/\phi(\beta)$ 都为正并随 $\beta$ 增大而增大。要使忙时延迟比例趋近指定 $\alpha\in(0,1)$，可先解 $C(\beta)=\alpha$，再按负荷 $R$ 选 $s=\lceil R+\beta\sqrt R\rceil$；由于 $s/R\to1$，所需的 $\beta_s$ 仍趋于 $\beta$。这是大规模配员近似，小系统仍可用 (28.1) 核算。

## 28.3　同一条人数曲线有截然不同的两侧

**推论 28.3（稳态人数的双侧极限）。** 令 $Z_s=(N_s-s)/\sqrt{s}$。它收敛到连续分布 $Z$，其负侧分布函数及正侧生存函数为
$$
\Pr(Z\le x)=(1-C(\beta))\,\frac{\Phi(x+\beta)}{\Phi(\beta)}\quad (x\le0),
\qquad
\Pr(Z>x)=C(\beta)e^{-\beta x}\quad(x\ge0).
\tag{28.4}
$$
负侧是平移的条件正态，正侧是指数尾，两侧交界没有原子。

**证明。** 对固定 $x<0$，当 $s$ 足够大，$N_s\le\lfloor s+x\sqrt{s}\rfloor$ 落在未全忙区。给定 $N_s<s$ 的分布就是截断的 $B_s$，所以分布函数为
$$
(1-C_s)\frac{\Pr(B_s\le\lfloor s+x\sqrt{s}\rfloor)}{\Pr(B_s\le s-1)}.
$$
用前述 Poisson 中心极限，其门槛趋于 $x+\beta$，得负侧公式。对 $x\ge0$，条件于 $N_s\ge s$，$N_s-s$ 服从从零开始的几何律。故 $\Pr(Z_s>x)=C_s\rho_s^{\lfloor x\sqrt{s}\rfloor+1}\to C(\beta)e^{-\beta x}$。两侧在零处的分布函数极限相同，右侧的连续表达说明没有原子。这就是[下一章](29_halfin_whitt_diffusion_and_invariant_law.md)将从时间演化中得到的稳态分布。

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1（一个平方根单位的备用量）。** 取 $\beta=1,\mu=1$。用 $\Phi(1)\simeq0.84134,\phi(1)\simeq0.24197$ 求延迟概率极限和 $\Pr(\sqrt{s}W_s>1)$ 的极限。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2（从三台机器的精确分布核对）。** 取 $s=3,\mu=1,\lambda_s=2$。算 $C_s$，写出 $W_s$ 的完整分布及平均等待。不要把 $W_s$ 与总逗留时间混在一起。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3（备用量小于平方根）。** 若系统仍稳定，但 $\beta_s>0$ 且 $\beta_s\to0$，从 (28.1) 与同样的 Poisson 近似判断 $C_s$ 的极限，再判断对任何固定 $t>0$，$\Pr(\sqrt{s}W_s>t)$ 趋于多少。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4（两侧已有的精确均值）。** 求 $(N_s-s)^+$ 的精确均值；用稳态到达与完成率的平衡，求 $(s-N_s)^+$ 的精确均值。再各除以 $\sqrt{s}$ 取极限。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5（指定目标怎样定台数）。** 给定延迟概率目标 $\alpha\in(0,1)$，证明存在唯一的正备用系数 $\beta$。对逐渐增大的负荷 $R$，验证配员 $s=\lceil R+\beta\sqrt R\rceil$ 确实满足定理 28.2 的负荷条件和延迟极限。

</div>
