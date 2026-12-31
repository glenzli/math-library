# #h-47fec220da0cc101 单位区间前两阶矩的可行条件

习题 #h-60babb287f4004bb（前两阶矩的测试）。 对 $D=2,m_0=1$，记 $m_1=m,m_2=s$。写出两个半正定块并推导完整可行条件，核对 $0\le m\le1,m^2\le s\le m$。

解答 #h-f534e0ba26b26dff（对应 @h-60babb287f4004bb）。$H_1=\begin{pmatrix}1&m\\m&s\end{pmatrix}$，$K_0=(m-s)$。第一个矩阵半正定当且仅当 $s\ge m^2$（左上角为一）；第二个当且仅当 $s\le m$。合并得 $m^2\le m$，所以 $0\le m\le1$。反过来 $0\le m\le1,m^2\le s\le m$ 立即保证两矩阵半正定，因此是完整的可行条件。
