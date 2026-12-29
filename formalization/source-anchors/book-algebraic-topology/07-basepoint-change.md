# #h-f7a6635bbc77df38 基点变换

命题 #h-6f87603d2036afd2（基点的变换）：对路径 $u:x\to y$，映射

$$
\Phi_u:\pi_1(X,x)\to\pi_1(X,y),\qquad
[\alpha]\longmapsto[\bar u*\alpha*u]
$$

是群同构。若 $H:X\times I\to Y$ 是从 $f$ 到 $g$ 的同伦，令 $\eta_z(t)=H(z,t)$。对每条路径 $\alpha:x\to y$，在 $\Pi_1(Y)$ 中有

$$
[f\circ\alpha]\,[\eta_y]=[\eta_x]\,[g\circ\alpha].
$$

证明：对两个在 $x$ 处的环路，两个共轭类的乘积中间出现 $u*\bar u$，可按命题 2.1 约去。故 $\Phi_u$ 保持乘法。用 $\Phi_{\bar u}$ 复合时，两侧都出现可约去的正反路径，得到两个恒等，故 $\Phi_u$ 为同构。

对第二项，在 $I^2$ 上取映射 $K(s,t)=H(\alpha(s),t)$。引理 2.2 的下边和右边分别给出 $f\circ\alpha$ 与 $\eta_y$，左边和上边分别给出 $\eta_x$ 与 $g\circ\alpha$，得所写等式。

习题 #h-2647f62080387304（基点变换的共轭关系）：设 $u,v:x\to y$ 是 $X$ 内两条路径。写出 $\Phi_u,\Phi_v:\pi_1(X,x)\to\pi_1(X,y)$ 之间的共轭关系，说明共轭所用的环路以哪一点为基点。

解答 #h-eeeccb7c88b33a4f（对应 @h-2647f62080387304）：令 $c=[\bar v*u]\in\pi_1(X,y)$，则 $c^{-1}=[\bar u*v]$。按照先走左边的乘法约定，对任意 $[\alpha]\in\pi_1(X,x)$，有

$$
c\,\Phi_u([\alpha])\,c^{-1}
=[\bar v*u*\bar u*\alpha*u*\bar u*v]
=[\bar v*\alpha*v]
=\Phi_v([\alpha]).
$$

中间两处 $u*\bar u$ 都可按命题 2.1 收缩为以 $x$ 为基点的常值路径。用于共轭的 $c$ 以 $y$ 为基点。
