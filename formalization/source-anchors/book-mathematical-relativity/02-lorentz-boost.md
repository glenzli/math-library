# #h-b31a1d41f4ac340d Lorentz boost 的零坐标伸缩与合成

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/01_minkowski_plane_and_lorentz_transformations.md`。沿用 @h-b56c8272bc809b26 的实 Minkowski 平面与 @h-17fd0bb367bce92e 的零坐标。

命题 #h-6485816e789a9576（定义 1.7 的 Lorentz 变换和 boost）：在 $V=\mathbb R^2$ 上，Lorentz 变换是满足 $q(Lv)=q(v)$ 对所有 $v$ 成立的实线性同构。记 $C=\cosh\eta=(e^\eta+e^{-\eta})/2$、$D=\sinh\eta=(e^\eta-e^{-\eta})/2$，教材的 boost 矩阵为 $B_\eta=\begin{pmatrix}C&D\\D&C\end{pmatrix}$。

命题 #h-c03aa4df7a64da6c（零坐标伸缩和不变量）：对任意实参数 $\eta$ 和向量 $v=(t,x)$，若 $B_\eta v=(t',x')$，则
$$
(t'+x',t'-x')=(e^\eta(t+x),e^{-\eta}(t-x)).
$$
所以 $q(B_\eta v)=q(v)$。又有 $\det B_\eta=\cosh^2\eta-\sinh^2\eta=1$，故矩阵作用给出 Lorentz 变换。对于任意 Lorentz 变换 $L$，还有 $B(Lu,Lv)=B(u,v)$、$I(LP,LQ)=I(P,Q)$。

**证明。** 在零坐标中，两个乘数的积是 1，故零坐标的乘积不变。配对的不变性由 @h-a21739e80a4e15a8 的极化恒等式和 $L(u+v)=Lu+Lv$ 得出，间隔的不变性直接使用 $L(Q-P)=LQ-LP$。

命题 #h-392609e716ead772（合成、逆与单射）：对所有 $\eta,\xi\in\mathbb R$，
$$
B_\eta B_\xi=B_{\eta+\xi},\qquad B_0=I_2,\qquad B_\eta^{-1}=B_{-\eta},\qquad
B_\eta=B_\xi\iff\eta=\xi.
$$

**证明。** 连续作用于任意向量时，分别相乘两零坐标中的指数倍率，再用零坐标变换可逆，得到矩阵乘法式。零参数的两个倍率都是 1，负参数的倍率是正参数的倒数。比较相等矩阵的第一行和可知 $e^\eta=e^\xi$，实指数的单射性给出参数相同。

习题 #h-c1adff7934125f04（由参数计算两个矩阵的积与逆）：设 $M=\frac14\begin{pmatrix}5&3\\3&5\end{pmatrix}$，$N=\frac13\begin{pmatrix}5&-4\\-4&5\end{pmatrix}$。求各自对应的 boost 参数，再用参数合成求 $MN$ 与 $(MN)^{-1}$。

解答 #h-51b601368ce57da2（对应 @h-c1adff7934125f04）：两矩阵第一行的和分别为 $2$、$1/3$，差分别为 $1/2$、$3$。故参数是 $\log 2$ 和 $\log(1/3)$。利用 @h-392609e716ead772 的矩阵群律可得 $MN=B_{\log(2/3)}$，逆为 $B_{-\log(2/3)}$。将伸缩倍率 $2/3$ 和 $3/2$ 代回半和、半差，得到两矩阵的对角元均为 $13/12$，非对角元分别为 $-5/12$ 和 $5/12$。
