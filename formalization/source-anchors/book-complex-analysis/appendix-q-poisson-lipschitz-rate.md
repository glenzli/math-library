# #h-9bca96fc5afb387b Lipschitz 边界数据的 Poisson 径向误差

习题 #h-553041a605f68dba（边界是 Lipschitz 的时候）：周期函数 G 的角变量 Lipschitz 常数 L，单位圆盘真实 Poisson 积分在 $1/2\le r<1$ 的一致径向误差不超过 $\pi L(1-r)\log(1+2/(1-r)^2)/2$。周期三角波数据 G 取 $[-\pi,\pi]$ 上 $|t|$，其径向误差不能一般改为 $O(1-r)$。

解答 #h-3565581cf32270ff（对应 @h-553041a605f68dba）：写 $h=1-r$，径向核为 $p_r(s)=h(1+r)/(h^2+4r\sin^2(s/2))$。用正弦上下界得 $h/(h^2+s^2)\le p_r(s)\le2h/(h^2+2s^2/\pi^2)$。周期换元、质量一及 Lipschitz 差值把误差控制为 $L/(2\pi)\int_{-\pi}^{\pi}|s|p_r(s)ds$，偶性及对数原函数给出精确上界。取 G 为距 $2\pi\mathbb Z$ 的距离，故连续、周期且全局 1-Lipschitz，在主周期恰为 $|t|$；在实半径位置用下界积分得到 $h\log(1+\pi^2/h^2)/(2\pi)$，误差与 h 之商无界。
