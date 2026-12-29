# #h-ba9e6b73db0f56fd 曲线的弧长倍率恰好相消

习题 #h-87f6002a7c96fde0（曲线的弧长倍率恰好相消）：在 $E=[1,2]\times[0,1]$ 上取 $f(x,y)=xy$。用水平曲线 $y=t/x$ 的图面积公式，求该区域 Lebesgue 测度经 $f$ 推前的密度，并检查总质量恰为 $1$。

解答 #h-b154c7dbd20d2d69（对应 @h-87f6002a7c96fde0）：若 $0<t<2$，水平曲线 $y=t/x$ 在给定矩形中的横坐标范围是 $[\max(1,t),2]$。沿这条曲线，
$$
d\mathscr H^1=\sqrt{1+t^2/x^4}\,dx,\qquad
|\nabla f|=\sqrt{x^2+(t/x)^2}=x\sqrt{1+t^2/x^4}.
$$
因此（9.6）给出的密度是 $\int_{\max(1,t)}^2 dx/x$，即
$$
\rho(t)=
\begin{cases}
\log2,&0<t<1,\\
\log(2/t),&1\le t<2,\\
0,&\text{其他}
\end{cases}
$$
（端点值不影响密度）。积分为
$\log 2+[t\log(2/t)+t]_{1}^{2}=1$，和原矩形面积吻合。
