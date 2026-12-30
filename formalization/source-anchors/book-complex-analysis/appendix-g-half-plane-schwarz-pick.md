# #h-0920ce04b108b913 上半平面 Schwarz–Pick 导数约束

习题 #h-09ae854904056c1b（上半平面的导数约束）：设 $\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}$。证明全纯函数 $F:\mathbb H\to\mathbb H$ 满足 $|F'(z)|/\operatorname{Im}F(z)\le1/\operatorname{Im}z$，某内点等号当且仅当 $F$ 为上半平面自同构。

解答 #h-8d3a332ad10a7c0f（对应 @h-09ae854904056c1b）：令 $T(z)=(z-i)/(z+i)$，$S(w)=i(1+w)/(1-w)$；直接计算 $1-|T(z)|^2=4\operatorname{Im}z/|z+i|^2$，$|T'(z)|=2/|z+i|^2$，$\operatorname{Im}S(w)=(1-|w|^2)/|1-w|^2$，故二者是互逆双全纯映射。共轭 $G=T\circ F\circ S$ 是圆盘自映射，由链式法则 $|G'(T(z))|\,|T'(z)|=|T'(F(z))|\,|F'(z)|$。代入圆盘 Schwarz–Pick 的导数约束并消去正因子即得原不等式。各分母严格正、换算保持等号；圆盘自同构与上半平面自同构通过 $T,S$ 共轭双向对应，故等号刚性完整转移。
