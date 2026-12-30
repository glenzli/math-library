# #h-3d99ee98ae09a97b 有限相对熵与正则 Bellman 更新

注 #h-e0ff91b5c75cf2af（有限相对熵与 Gibbs 分布）。基准分布 $q$ 在全部可行动作上严格为正。温度为 $\tau>0$，动作分布 $p$ 的额外成本为 $\tau\mathrm{KL}(p\|q)$，其中 $\mathrm{KL}(p\|q)=\sum_a p_a\log(p_a/q_a)$，零质量项为零。给定候选成本 $Q$，归一化常数 $Z=\sum_a q_a e^{-Q_a/\tau}$ 为正，Gibbs 分布逐格为 $q_a e^{-Q_a/\tau}/Z$。

命题 #h-adc6cafe2b82f844（相对熵变分恒等式）。对于任意有限动作分布 $p$，期望成本加相对熵代价等于 $-\tau\log Z+\tau\mathrm{KL}(p\|p^\star)$，其中 $p^\star$ 是 Gibbs 分布。归一化使各项的线性修正求和为零，逐格的对数不等式给出相对熵非负，且仅在两分布相同时取等。因此唯一取到最小值的分布为 $p^\star$，最小值为 $-\tau\log Z$。

注 #h-c5acceee4f827c21（正则 Bellman 更新）。对状态 $x$ 的动作成本使用 $Q_v(x,a)=c(x,a)+\beta\sum_y P(y\mid x,a)v(y)$。把变分最小值应用到这一排成本，得到 $T_\tau v(x)=-\tau\log\sum_a q(a\mid x)e^{-Q_v(x,a)/\tau}$，每一状态的唯一取小分布为对应的 Gibbs 分布。
