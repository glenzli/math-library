# #h-846fe9937863453e 速度参数、快度与矩阵符号

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/04_rapidity_and_boost_composition.md`。时间坐标取 $T=ct$，其中 $c>0$。

命题 #h-7041714ab09a32b8（定义 4.1 的速度矩阵）：对 $|v|<c$，记 $\beta=v/c$，$\gamma=1/\sqrt{1-\beta^2}$。共同零点下换系的矩阵为
$$
B(\beta)=\begin{pmatrix}\gamma&-\gamma\beta\\-\gamma\beta&\gamma\end{pmatrix}.
$$
这是 @h-2c82f9eb04b08b48 中实线性映射在按时间、空间排列的标准坐标列上的矩阵。

命题 #h-9774ee5806e18c37（定义 4.2 的快度）：当 $|\beta|<1$，
$$
\eta(\beta)=\ln\bigl(\gamma(1+\beta)\bigr)
 =\frac12\ln\frac{1+\beta}{1-\beta}=\operatorname{artanh}(\beta).
$$
本章的速度矩阵等于 @h-6485816e789a9576 中参数为 $-\eta(\beta)$ 的矩阵。

命题 #h-dad85bd3bb26a869（定义 4.3 的双曲正切）：对每个实数 $s$，$\cosh s>0$，且 $\tanh s=\sinh s/\cosh s$。此处直接对应 Mathlib 的定义及定理。

命题 #h-aea284871edda870（快度与速度参数）：$\operatorname{artanh}$ 将 $(-1,1)$ 一一对应到 $\mathbb R$，逆向为 $\tanh$。对相应的参数，$v=c\tanh\eta$、$\gamma=\cosh\eta$、$\gamma\beta=\sinh\eta$，故 $B(\beta)$ 的两个非对角元均为 $-\sinh\eta$。

习题 #h-6fb35c7b381dcc87（核对变换方向）：设 $c>0$、$L>0$，新系相对旧系速度为 $-3c/5$。求 $\beta,\gamma,\eta$ 以及事件 $(5L,L)$ 在新系的坐标，再用逆变换核对。

解答 #h-7a1a1e4b4ecf6f2b（对应 @h-6fb35c7b381dcc87）：$\beta=-3/5$、$\gamma=5/4$、$\eta=-\ln2$。正向用速度参数 $-3/5$ 得到 $(7L,5L)$；将参数反号得到逆变换，应用于该结果恢复 $(5L,L)$。
