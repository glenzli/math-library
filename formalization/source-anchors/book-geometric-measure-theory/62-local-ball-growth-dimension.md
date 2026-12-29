# #h-8e7cb7838751fd51 从几乎处处局部球增长得到维数下界

习题 #h-5379f3a980912830（从几乎处处局部球增长得到维数下界）：设有限非零 Borel 测度 $\mu$ 集中于 Borel 集 $E$。若对 $\mu$ 几乎每个 $x\in E$，存在依赖于 $x$ 的有限 $A_x>0$ 与 $r_x>0$，使 $\mu(\overline B(x,r))\le A_xr^s$ 对 $0<r<r_x$ 成立，证明 $\dim_H E\ge s$。提示：先在球心和尺度上选出参数统一的正质量 Borel 子集，再限制测度。

解答 #h-253779ce463c6a5e（对应 @h-5379f3a980912830）：对每个整数 $m\ge1$，令 $A_m$ 由 $E$ 中所有满足下列条件的点构成：对每个有理数 $q\in(0,1/m)$，有 $\mu(\overline B(x,q))\le m q^s$。对固定 $q$，球质量是联合 Borel 指标函数 $\mathbf1_{\{|x-y|\le q\}}$ 对 $y$ 的积分，故关于 $x$ 可测。$A_m$ 是可数多个 Borel 条件的交。几乎所有 $x\in E$ 都属于至少一个这样的 $A_m$：只需把 $m$ 取到 $m\ge A_x$ 且 $1/m\le r_x$。所以有某个 $m$ 使 $\mu(A_m)>0$。对每个 $x\in A_m$ 与实数 $0<r<1/m$，取有理数 $q_j\downarrow r$ 且 $q_j<1/m$；闭球递减到闭球 $\overline B(x,r)$，由有限性和测度的上连续性得到 $\mu(\overline B(x,r))\le mr^s$。

令 $\nu=\mu|_{A_m}$。若 $\overline B(y,r)$ 与 $A_m$ 相交且 $r<1/(2m)$，取其中一个 $x\in A_m$，则 $\overline B(y,r)\subseteq\overline B(x,2r)$，故 $\nu(\overline B(y,r))\le m(2r)^s$；若不交就是零。对更大的 $r$，用 $\nu(\overline B(y,r))\le\nu(\mathbb R^d)\le\nu(\mathbb R^d)(2m)^s r^s$。于是命题 6.2 可用于这个非零限制测度，给出 $\dim_HE\ge s$。
