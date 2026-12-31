# 圆周上的稠密性与 Parseval 恒等式

命题 #h-b395b08a7b3d8fba（圆周上的连续与三角多项式逼近）。在 $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ 上取归一化测度 $dm=dx/(2\pi)$。对每个 $1\le p<\infty$，复值连续函数和由 $x\mapsto e^{ikx}$ 生成的三角多项式分别在 $L^p(\mathbb T,dm;\mathbb C)$ 中稠密。

推论 #h-7cf3d4db7e1571de（一般平方可积函数的 Parseval 恒等式）。对每个 $f\in L^2(\mathbb T,dm;\mathbb C)$，令 $\widehat f(k)=\int_{\mathbb T}f(x)e^{-ikx}\,dm(x)$，$S_Nf=\sum_{k=-N}^N \widehat f(k)e^{ikx}$。则 $S_Nf$ 在 $L^2$ 中趋于 $f$，且 $\|f\|_2^2=\sum_{k\in\mathbb Z}|\widehat f(k)|^2$。
