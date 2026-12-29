# #h-7bf8648b1ccc8c15 平直屏幕的共同顶点与非零旋转

习题 #h-67af332c9abcac40（习题 18.1）。在平直时空的屏幕上，从共同顶点 $A(0)=0$、$A'(0)=I$ 出发。求 $A,D,\theta$ 并判断正仿射时间的焦点。

解答 #h-9b14b40e70a93e80（对应 @h-67af332c9abcac40）。零曲率给 $A''=0$，所以 $A(t)=tI$。当 $t>0$ 时 $\det A=t^2>0$、$D=t$、$B=I/t$ 和 $\theta=2/t$。初顶点虽退化，之后的光束一直正则并膨胀。

习题 #h-27e5a977ee1151ec（习题 18.3）。令 $A(t)=(1-at)I+btJ$，其中 $a,b>0$、$J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$。求初膨胀、行列式、Wronskian 并比较 @h-4ba17cc4992c3a13 的无旋条件。

解答 #h-b2e4faa0618966c0（对应 @h-27e5a977ee1151ec）。初点 $A(0)=I$，$A'=-aI+bJ$ 给 $\theta(0)=-2a<0$，但 $\det A=(1-at)^2+b^2t^2$ 对所有实 $t$ 严格为正。Wronskian 恒等于 $2bJ\ne0$，因此该解不具备无旋聚焦定理的零 Wronskian 假设。
