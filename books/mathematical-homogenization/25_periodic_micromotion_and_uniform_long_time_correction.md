# 第二十五章　完整周期之间的小运动，也要还原到慢方程里

上一章把周期端点的状态替换成常系数方程。这个替换在完整周期上有效，却看不到周期前半段与后半段不同的衰减方向。另一件事是，即便每一时刻的耗散矩阵都有零模，平均后仍可能让所有方向都衰减。把这两点分开，就能给任意观测时刻写出一个二阶精度的近似。例如交替消减两个不同方向的分量，每一步会漏下一个方向，整周期却可能一个也不漏。

## 25.1　周期因子与任意起止相位

沿用[第二十四章](24_dissipative_period_log_commutator_and_symmetry.md)的有限维约定，取 $\varepsilon$ 足够小使 $B_\varepsilon$ 已定义。令
$$
    V_\varepsilon(r)=U_\varepsilon(\varepsilon r,0),\qquad
    P_\varepsilon(r)=V_\varepsilon(r)e^{-\varepsilon r B_\varepsilon}
                                  \quad(r\ge0).
$$
周期性给 $V_\varepsilon(r+1)=V_\varepsilon(r)M_\varepsilon$。因为 $M_\varepsilon=e^{\varepsilon B_\varepsilon}$ 与 $e^{-\varepsilon r B_\varepsilon}$ 交换，$P_\varepsilon$ 周期为一。由整个传播矩阵的分解和合成律，任意 $t\ge s\ge0$ 都可写成
$$
       U_\varepsilon(t,s)=P_\varepsilon(t/\varepsilon)
                              e^{(t-s)B_\varepsilon}
                                  P_\varepsilon(s/\varepsilon)^{-1}.
 \tag{25.1}
$$
这两个边缘因子分别把终点与起点放回实际周期相位。

保留[第二十三章](23_noncommuting_dissipative_matrix_averaging_and_order.md)的原函数
$Q(r)=\int_0^r(H(v)-\bar H)\,dv$，它周期为一。因为 $V_\varepsilon(r)=I-\varepsilon\int_0^r H(v)\,dv+O(\varepsilon^2)$，
$e^{-\varepsilon r B_\varepsilon}=I+\varepsilon r\bar H+O(\varepsilon^2)$，可得
$$
     P_\varepsilon(r)=I-\varepsilon Q(r)+O(\varepsilon^2),\qquad
     P_\varepsilon(r)^{-1}=I+\varepsilon Q(r)+O(\varepsilon^2)
 \tag{25.2}
$$
在 $r\in[0,1]$ 一致；周期性使它们对所有相位也一致。逆矩阵的展开是单位阵附近的 Neumann 级数。$Q(0)=Q(1)=0$，所以在每个整数周期端点，精确周期因子等于单位阵。

## 25.2　平均矩阵的公共核

**引理 25.1（零损耗方向是公共零方向）。** 设 $N=\ker\bar H$。则几乎每个 $r$ 都有 $H(r)|_N=0$，且 $H(r)$ 保持正交补 $N^\perp$。反过来，若一个向量被几乎处处的 $H(r)$ 消去，它也属于 $N$。

**证明。** 对 $u\in N$，$\int_0^1u^*H(r)u\,dr=0$。被积式非负，故 $u^*H(r)u=0$ 几乎处处；由非负矩阵的正平方根，$H(r)^{1/2}u=0$，也就有 $H(r)u=0$。为得到对所有 $u\in N$ 同时适用的零测集，只需对 $N$ 的一份有限基取对应例外集合的并。由自伴性，$H(r)$ 在 $N^\perp$ 上的像仍垂直于 $N$。逆向对 $H(r)u=0$ 积分即可。$\square$

因此精确演化在 $N$ 上是恒等，$B_\varepsilon,K,Q(r)$ 在该空间上为零；在 $N^\perp$ 上它们同时保持该空间。若 $N^\perp$ 非零，$\bar H$ 在此空间的最小特征值 $\gamma$ 严格为正。这是平均产生的衰减率下界，并不要求单个 $H(r)$ 有相同的下界。

## 25.3　包含内部相位的全时间二阶近似

记 $G_\varepsilon=-\bar H+\varepsilon K$，其中 $K$ 是 (24.2) 的交换子项。

**定理 25.2（任意时刻的全局估计）。** 存在依赖 $H$、但不依赖 $t,s,\varepsilon$ 的常数 $C$，使充分小的 $\varepsilon>0$ 下
$$
 \sup_{t\ge s\ge0}\left\|U_\varepsilon(t,s)
       -[I-\varepsilon Q(t/\varepsilon)]e^{(t-s)G_\varepsilon}
                          [I+\varepsilon Q(s/\varepsilon)]\right\|_{\rm op}
                                  \le C\varepsilon^2.
 \tag{25.3}
$$

**证明。** 若 $N^\perp=\{0\}$，引理给 $H=0$ 几乎处处，两边传播均恒等。否则只在 $N^\perp$ 作估计，在 $N$ 上两套表达式恰相同。$K$ 斜 Hermitian，故 $G_\varepsilon$ 的 Hermitian 部分是 $-\bar H\preceq-\gamma I$。由 (24.2)，$\|B_\varepsilon-G_\varepsilon\|\le C_1\varepsilon^2$，所以充分小的 $\varepsilon$ 使 $B_\varepsilon$ 的 Hermitian 部分也不超过 $-\gamma I/2$。对各常系数方程求能量导数，得范数界 $e^{-\gamma u}$ 与 $e^{-\gamma u/2}$。按矩阵乘法顺序用 Duhamel，
$$
 \begin{aligned}
  e^{uB_\varepsilon}-e^{uG_\varepsilon}
      &=\int_0^u e^{(u-v)B_\varepsilon}
                  (B_\varepsilon-G_\varepsilon)e^{vG_\varepsilon}\,dv ,\\
  \|e^{uB_\varepsilon}-e^{uG_\varepsilon}\|
      &\le C_1\varepsilon^2 u e^{-\gamma u/2}.
 \end{aligned}
$$
右边对 $u\ge0$ 的上确界为 $O(\varepsilon^2)$。最后在 (25.1) 中替换中间常系数演化、再由 (25.2) 分别替换两端因子；所有因子的范数一致有界，三项误差各为 $O(\varepsilon^2)$。$\square$

直接丢弃 $K,Q$ 项也得一致的 $O(\varepsilon)$ 平均误差：两端因子各差 $O(\varepsilon)$，并且用相同的 Duhamel 估计比较 $G_\varepsilon$ 与 $-\bar H$，中间误差至多 $C_2\varepsilon u e^{-\gamma u/2}$。这里有限维条件至关重要，尤其用到 $N^\perp$ 不为空时正特征值有正最小者；无限维平均算子即使没有核，谱也可能逼近零。

**例：镜像消除了交换子，却消不掉周期内偏差。** 采用 24.3 节的四分之一、二分之一、四分之一排列，$K=0$。在 $t=\varepsilon/4,s=0$，实际传播是 $e^{-\varepsilon H_1/4}$；与平均方程 $e^{-\varepsilon\bar H/4}$ 比较，一阶差是 $-\varepsilon(H_1-H_2)/8$。若 $H_1\ne H_2$，这一差确实有 $O(\varepsilon)$ 主项，而 $Q(1/4)=(H_1-H_2)/8$ 正好补上它。完整周期整点的二阶平均精度并不延伸到周期内，除非保留这份修正。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　瞬时全有零特征值，平均却没有。** 对例23.4 的两个投影，各使用半周期，求平均矩阵 $\bar H$ 的最小特征值和公共核。指出 (25.3) 适用而 (23.4) 不能直接给全时间界的原因。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　公共零轴加上后失去什么。** 将上题两个 $2\times2$ 投影各扩成 $3\times3$ 块对角矩阵，在最后一维填零。用引理25.1 给出整个三维空间上 $U_\varepsilon(t,s)$ 的范数以及 $N^\perp$ 上的二阶近似结论。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　整段协议全部交换时。** 假设 $H(r)$ 在一个固定正交基下全部对角。写出 (25.1) 中 $B_\varepsilon$ 和 $P_\varepsilon$ 的精确式，比较 $Q$ 在精确式和 (25.2) 中的角色。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　同一相位的起点与终点。** 若 $s=m\varepsilon$、$t=k\varepsilon$，$k\ge m$ 为整数，(25.3) 的两端修正如何变化？若 $s/\varepsilon$ 和 $t/\varepsilon$ 有同一非整数部分 $r$，说明为什么只知两端为同一相位还不能把它们直接删掉。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　平均为零的非负周期。** 若 $\bar H=0$，证明这个模型没有可以隐藏的周期耗散或交换子项，并写出传播矩阵。

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
