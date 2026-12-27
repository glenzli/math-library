# #h-edbe56758c8e0117 端点斜率包络和精确最优常数

设一段区间为 $[0,\ell]$，其中 $\ell>0$。给端点函数值 $f(0)=a,f(\ell)=b$ 及斜率 $f'(0)=u,f'(\ell)=v$。希望延拓为 $F\in C^{1,1}([0,\ell])$，即 $F$ 连续可微且 $F'$ Lipschitz 连续，并要求
$$
 |F'(s)-F'(t)|\le M|s-t|.
$$
先设 $M>0$。必要的端点条件是 $|v-u|\le M\ell$。在此条件下，定义上、下包络
$$
 \begin{aligned}
 L(t)&=\max\{u-Mt,v-M(\ell-t)\},\\
 U(t)&=\min\{u+Mt,v+M(\ell-t)\}.
 \end{aligned}
$$
二者分别在两个端点恰为 $u,v$，满足 $L\le U$，而任何可能的导数 $g=F'$ 必须逐点满足 $L(t)\le g(t)\le U(t)$。包络本身也是 $M$-Lipschitz 函数，因为两个同常数 Lipschitz 函数的最大值和最小值仍具有相同常数。

引理 #h-aa930d0f1e399f12（包络积分的精确宽度）：记 $\Delta=v-u$，$T=\ell(u+v)/2$。则
$$
 \int_0^\ell L(t)\,dt=T-\frac{M\ell^2}{4}+\frac{\Delta^2}{4M},
 \quad
 \int_0^\ell U(t)\,dt=T+\frac{M\ell^2}{4}-\frac{\Delta^2}{4M}. \tag{35.1}
$$

**证明。** 两条直线 $u+Mt$ 与 $v+M(\ell-t)$ 相交，得上包络转换点 $t_+=(\ell+\Delta/M)/2$，端点条件保证它在闭区间内。$U$ 与端点连线 $u+\Delta t/\ell$ 的差为非负折线三角形，其底长 $\ell$，高为
$$
 (M-\Delta/\ell)t_+=\frac{M\ell^2-\Delta^2/M}{2\ell}.
$$
面积是 $M\ell^2/4-\Delta^2/(4M)$（端点临界情形退化为零）。端点连线的积分为 $T$，故得上包络积分。对负斜率数据 $-u,-v$，其上包络是原下包络的负，$\Delta$ 变号而平方不变，故得另一条公式。证毕。

记函数值偏离端点斜率梯形积分的量为
$$
 R=b-a-\frac{\ell}{2}(u+v).
$$

定理 #h-3cd4f20c249bbf05（两端值与斜率的最优延拓）：存在满足四个端点条件且导数 Lipschitz 常数不超过 $M>0$ 的函数，当且仅当
$$
 |v-u|\le M\ell,\quad
 |R|\le\frac{M\ell^2}{4}-\frac{(v-u)^2}{4M}. \tag{35.2}
$$
最小可行 Lipschitz 常数为
$$
 M_*=\frac{2|R|+\sqrt{4R^2+\ell^2(v-u)^2}}{\ell^2}. \tag{35.3}
$$

**证明。** 必要性：导数在两个包络之间，而微积分基本定理要求其积分为 $b-a$；由 (35.1) 得 (35.2)。充分性：若两个包络积分不同，选择
$$
 \theta=\frac{b-a-\int_0^\ell L}{\int_0^\ell U-\int_0^\ell L}\in[0,1]
$$
并取 $g=(1-\theta)L+\theta U$。它保持端点斜率，具有 $M$-Lipschitz 常数，且积分恰等于 $b-a$。令 $F(t)=a+\int_0^t g(s)\,ds$ 即得。若包络积分相同，则连续函数 $U-L\ge0$ 的积分为零，故二者处处相等，取 $g=L$ 即可。

将第二个不等式乘以 $4M$ 并整理为
$$
 \ell^2M^2-4|R|M-(v-u)^2\ge0.
$$
此二次式的非负根为 (35.3)。任何正数 $M$ 满足此式时自动满足第一条端点条件。若 $M_*>0$，取等号即可由上述构造达到它。若 $M_*=0$，则 $u=v$ 且 $b-a=\ell u$，相应仿射函数达到零常数，也处理了 $M=0$ 的情形。证毕。
