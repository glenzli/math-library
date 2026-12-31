# #h-a27376bb77df27d6 两点费用表的最小加法合成

习题 #h-04e93e111aadf901（费用合成与并列最优）：在只对角距离为零、其他距离为无穷的二点空间之间，给定 $P=\left(\begin{smallmatrix}2&5\\\infty&1\end{smallmatrix}\right)$ 和 $Q=\left(\begin{smallmatrix}4&0\\1&3\end{smallmatrix}\right)$。计算 $Q\circ P$，指出两个不同中间点都达到最优的表项。

解答 #h-27c0ac9380bf17be（对应 @h-04e93e111aadf901）：行对应起点，列对应终点。经中间点 $y$ 的费用为 $P(x,y)+Q(y,z)$，所以对每一项取两条线路费用的最小值。计算给出
$$
 Q\circ P=
 \begin{pmatrix}
 \min(2+4,5+1)&\min(2+0,5+3)\\
 \min(\infty+4,1+1)&\min(\infty+0,1+3)
 \end{pmatrix}
 =\begin{pmatrix}6&2\\2&4\end{pmatrix}.
$$
左上表项的两条线路花费分别为 $2+4$ 与 $5+1$，都达到最小值 $6$。
