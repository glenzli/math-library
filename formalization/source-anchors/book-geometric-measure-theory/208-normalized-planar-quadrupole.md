# #h-e3f468948f27b7a6 平面二倍角径向图的面积约束、周长与对称差

习题 #h-882c6be1d90b21bc（平面二倍角径向图的面积约束、周长与对称差）：在 $d=2$ 中取 $r_t(\theta)=a_t(1+t\cos2\theta)$，选择 $a_t>0$ 使 $E_{r_t-1}$ 面积为 $\pi$。算周长差的二阶首项和 $|E_{r_t-1}\triangle B|$ 的一阶首项，并说明质心为零。

解答 #h-3d6ab3ac29f33622（对应 @h-882c6be1d90b21bc）：由面积公式，$(1/2)\int_0^{2\pi} r_t^2\,d\theta=\pi a_t^2(1+t^2/2)$，故 $a_t=(1+t^2/2)^{-1/2}$。于是 $u_t=t\cos2\theta-t^2/4+O(t^3)$，余项在 $C^1$ 下成立。利用 $\int\cos^22\theta=\int\sin^22\theta=\pi$，得到 $L=\pi t^2+O(|t|^3)$、$G=4\pi t^2+O(|t|^3)$。命题 24.1 因此给 $P(E_{u_t})-2\pi=(3\pi/2)t^2+O(|t|^3)$。对称差是 $\frac12\int |r_t^2-1|\,d\theta$，而 $r_t^2-1=2t\cos2\theta+O(t^2)$ 一致成立，故其首项为 $|t|\int_0^{2\pi}|\cos 2\theta|\,d\theta=4|t|$，余项 $O(t^2)$。半径在 $\theta\mapsto\theta+\pi$ 下不变，区域中心对称，质心为零。
