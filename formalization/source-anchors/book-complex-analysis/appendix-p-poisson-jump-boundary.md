# #h-88ee7901b295ec43 Poisson 积分在边界跳点处的不同极限

习题 #h-2ade7c9db1c15ca3（边界跳点的不同趋近方式）：$G(t)=\operatorname{sign}(\sin t)$，即原题周期阶跃数据。令 $U$ 为真实归一化 Poisson 积分。证明正实半径 $U(r)=0$，而 $z_\pm(r)=r e^{\pm i\sqrt{1-r}}$ 上的极限分别为 $\pm1$，三路径趋于同一边界点 $1$。

解答 #h-6c8063f58cf8cfbf（对应 @h-2ade7c9db1c15ca3）：真实周期换元把 $U(re^{i\theta})$ 写成 $(2\pi)^{-1}\int_{-\pi}^\pi p_r(s)G(\theta+s)\,ds$，其中 $p_r(s)=(1-r^2)/((1-r)^2+4r\sin^2(s/2))$ 为偶函数，$G$ 奇，故 $U(re^{-i\theta})=-U(re^{i\theta})$，特别 $U(r)=0$。记 $h=1-r$、$\delta=\sqrt h$；当 $1/2\le r<1,0<|s|\le\pi$，实正弦线性界给出 $p_r(s)\le\pi^2 h/s^2$。对 $\theta=\delta$，若 $|s|<\delta$ 则 $G(\delta+s)=1$；其余区域有 $|G-1|\le2$，从而整个周期上 $|p_r(s)(G(\delta+s)-1)|\le8\pi^2h/(\delta+|s|)^2$。真实积分估计 $\int_{-\pi}^\pi(\delta+|s|)^{-2}ds\le2/\delta$，加上核质量一，得到 $|U(z_+(r))-1|\le8\pi\sqrt h$，趋于零。由奇对称得另一极限 $-1$。两个曲线和正实半径均趋于 $1$，故边界全方向极限不存在。这里使用略宽但同样趋零的误差上界，原题的三个极限保持精确。
