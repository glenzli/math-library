# 实际等亮 Gaussian 模态的 Gamma 分布卷积归纳

习题 #h-e3f39cfe1feb64a1（源练习 13.2）：取正整数 $r\ge1$、正特征值 $\lambda>0$，构造 $r$ 个实际独立正则复 Gaussian 模态，实虚二分量方差各为 $\lambda/2$，求实际总模平方能量 $Q=\sum_{j=1}^r|Z_j|^2$ 的概率分布，给出密度并证明卷积归纳。

解答 #h-82dbaa76fd30af76（对应 @h-e3f39cfe1feb64a1）：每个实际二维正态产品概率空间的平方半径为率 $1/\lambda$ 的实际指数分布，实际有限产品测度上各模平方和的推前概率分布通过实际可测产品同构等于逐次真实卷积。设 $n$ 个模态的密度为 $q^{n-1}e^{-q/\lambda}/(\lambda^n(n-1)!)$（$q>0$，非正半轴可取零），与单模指数密度卷积后正半轴仅余真实幂积分 $\int_0^q x^{n-1}dx=q^n/n$，负半轴为零。归纳得 $Q\sim\mathrm{Gamma}(r,1/\lambda)$（形状 $r$、率 $1/\lambda$、尺度 $\lambda$），实际 withDensity 概率测度的密度为
$$
f(q)=\begin{cases}q^{r-1}e^{-q/\lambda}/[\lambda^r(r-1)!],&q>0;\\0,&q\le0.\end{cases}
$$
其中端点 $0$ 的密度值不影响 Lebesgue 测度下的概率律，严格证实本写法。只给数学独立 Gaussian 概率模型，不涉及其他实物或设备。
